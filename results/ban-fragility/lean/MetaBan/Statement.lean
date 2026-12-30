import Mathlib

/-!
# How many Pokémon can a fragile metagame have?

A "team" is one complete build that a player could bring to a match. A metagame is a finite set of
legal teams in which every matchup has a clear winner. The first half bans Pokémon, which removes
every team that uses them. The second half bans single teams.
This file has the definitions and the statements. The proofs are in the other files.
-/

open Finset

namespace MetaBan

/-- A metagame: between two different teams, exactly one beats the other. -/
structure Meta (V : Type) where
  beats : V → V → Bool
  irrefl : ∀ a, beats a a = false
  clear : ∀ a b, a ≠ b → beats a b = !beats b a

variable {V : Type} [Fintype V] [DecidableEq V]

/-- What `a` scores against `b`: `1` for a win, `-1` for a loss, `0` for the mirror match. -/
def Meta.score (M : Meta V) (a b : V) : ℤ :=
  (if M.beats a b then 1 else 0) - (if M.beats b a then 1 else 0)

/-- `p` is an optimal mixed strategy when exactly the teams in `A` are allowed: a probability
distribution on `A` that does not lose on average to any team in `A`. -/
structure Meta.IsOptimal (M : Meta V) (A : Finset V) (p : V → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ p a
  allowed : ∀ a, a ∉ A → p a = 0
  total : ∑ a, p a = 1
  safe : ∀ b ∈ A, 0 ≤ ∑ a, p a * (M.score a b : ℝ)

/-- There is always exactly one optimal strategy, so "the optimal strategy" makes sense. -/
def OptimalExistsUnique : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (M : Meta V) (A : Finset V), A.Nonempty →
    ∃! p, M.IsOptimal A p

/-! ## Banning a Pokémon -/

/-- The usage of the Pokémon `c`: how often the strategy `x` brings a team with `c` on it. Here
`roster T` is the set of Pokémon on the team `T`. Different teams may have the same roster. -/
def usage {P : Type} [DecidableEq P] (roster : V → Finset P) (x : V → ℝ) (c : P) : ℝ :=
  ∑ T with c ∈ roster T, x T

/-- Whichever Pokémon with positive usage is banned, either no legal team is left, or the new
optimal strategy uses at most `j` teams. -/
def Meta.PokemonFragile {P : Type} [DecidableEq P] (M : Meta V) (roster : V → Finset P)
    (x : V → ℝ) (j : ℕ) : Prop :=
  ∀ c, 0 < usage roster x c →
    (∀ T, c ∈ roster T) ∨ ∃ q, M.IsOptimal {T | c ∉ roster T} q ∧ #{T | q T ≠ 0} ≤ j

/-- If teams have at most `k` Pokémon and every ban of a used Pokémon leaves at most three teams in
use, then at most `7 * k` Pokémon are used. For teams of six this is 42. -/
def PokemonBound : Prop :=
  ∀ (V P : Type) [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] (M : Meta V)
    (roster : V → Finset P) (k : ℕ) (x : V → ℝ),
    (∀ T, #(roster T) ≤ k) → M.IsOptimal univ x → M.PokemonFragile roster x 3 →
      #{c | 0 < usage roster x c} ≤ 7 * k

/-- The same with "at most `j` teams" in place of "at most three". -/
def PokemonGeneralBound : Prop :=
  ∀ (V P : Type) [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] (M : Meta V)
    (roster : V → Finset P) (k j : ℕ) (x : V → ℝ),
    (∀ T, #(roster T) ≤ k) → M.IsOptimal univ x → M.PokemonFragile roster x j →
      #{c | 0 < usage roster x c} ≤ (j.factorial + j + 1) * k

/-- The number `7 * k` is reached. There are `7 * k` Pokémon, every choice of `k` of them is a legal
team, every Pokémon is used, and every ban leaves at most three teams in use. -/
def PokemonBoundReached : Prop :=
  ∀ k : ℕ, 0 < k → ∃ (M : Meta {S : Finset (Fin 7 × Fin k) // #S = k})
    (x : {S : Finset (Fin 7 × Fin k) // #S = k} → ℝ),
    M.IsOptimal univ x ∧ (∀ c, 0 < usage (fun T => T.1) x c) ∧
      M.PokemonFragile (fun T => T.1) x 3

/-- Banning a most-used Pokémon can do almost anything, at any size. For every `m` there is a
metagame with `(2 * m + 3) * k` Pokémon, all of them used, in which every choice of `k` Pokémon is a
legal team. The Pokémon `c` and `d` are tied for the highest usage. Banning `c` leaves one team in
use, and banning `d` leaves `2 * m + 1` teams in use. -/
def MostUsedNoLimit : Prop :=
  ∀ k m : ℕ, 0 < k → ∃ (P : Type) (_ : Fintype P) (_ : DecidableEq P)
    (M : Meta {S : Finset P // #S = k}) (x : {S : Finset P // #S = k} → ℝ) (c d : P),
    Fintype.card P = (2 * m + 3) * k ∧ M.IsOptimal univ x ∧
      (∀ e, 0 < usage (fun T => T.1) x e) ∧
      (∀ e, usage (fun T => T.1) x e ≤ usage (fun T => T.1) x c) ∧
      (∀ e, usage (fun T => T.1) x e ≤ usage (fun T => T.1) x d) ∧
      (∃ q, M.IsOptimal {T | c ∉ T.1} q ∧ #{T | q T ≠ 0} = 1) ∧
      ∃ q, M.IsOptimal {T | d ∉ T.1} q ∧ #{T | q T ≠ 0} = 2 * m + 1

/-- A ban can add viable teams and make one Pokémon mandatory. For every `k ≥ 1` and `m` there is a
metagame with teams of `k + 1` Pokémon in which three teams are used and the Pokémon `g` is on none
of them. After `c` is banned, `2 * m + 1` teams are used, and `g` is on every one. -/
def CanBecomeMandatory : Prop :=
  ∀ k m : ℕ, 0 < k → ∃ (V P : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : DecidableEq P)
    (M : Meta V) (roster : V → Finset P) (x q : V → ℝ) (c g : P),
    (∀ T, #(roster T) = k + 1) ∧ Function.Injective roster ∧
      M.IsOptimal univ x ∧ #{T | x T ≠ 0} = 3 ∧ usage roster x g = 0 ∧
      M.IsOptimal {T | c ∉ roster T} q ∧ #{T | q T ≠ 0} = 2 * m + 1 ∧ usage roster q g = 1

/-- A limit on this. If at most `j` teams are used after `c` is banned, and `g` is on all of them,
then before the ban the usage of `g` plus `j! + 1` times the usage of `c` was at least 1. For
`j = 3` the factor `7` can be replaced by `4`. -/
def MandatoryLimit : Prop :=
  ∀ (V P : Type) [Fintype V] [DecidableEq V] [DecidableEq P] (M : Meta V) (roster : V → Finset P)
    (x q : V → ℝ) (c g : P) (j : ℕ), M.IsOptimal univ x → M.IsOptimal {T | c ∉ roster T} q →
      #{T | q T ≠ 0} ≤ j → (∀ T, q T ≠ 0 → g ∈ roster T) →
        1 ≤ usage roster x g + (j.factorial + 1) * usage roster x c ∧
          (j = 3 → 1 ≤ usage roster x g + 4 * usage roster x c)

/-! ## Banning a single team -/

/-- A metagame is healthy if the optimal strategy uses every team. -/
def Meta.Healthy (M : Meta V) : Prop :=
  ∃ p, M.IsOptimal univ p ∧ ∀ a, 0 < p a

/-- Whichever single team is banned, the new optimal strategy uses at most `k` teams. -/
def Meta.Fragile (M : Meta V) (k : ℕ) : Prop :=
  ∀ v, ∃ q, M.IsOptimal (univ.erase v) q ∧ #{a | q a ≠ 0} ≤ k

/-- The seven-team metagame in which team `i` beats teams `i + 1`, `i + 2` and `i + 4`,
counting modulo 7. -/
def seven : Meta (Fin 7) where
  beats i j := j - i = 1 ∨ j - i = 2 ∨ j - i = 4
  irrefl := by decide
  clear := by decide

/-- Two metagames are the same up to renaming the teams. -/
def Same {W : Type} (M : Meta V) (N : Meta W) : Prop :=
  ∃ e : V ≃ W, ∀ a b, M.beats a b = N.beats (e a) (e b)

/-- The healthy metagames that every single ban cuts down to at most three teams are exactly the
healthy ones with three or five teams, and `seven`. -/
def Classification : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (M : Meta V),
    (M.Healthy ∧ M.Fragile 3) ↔
      (M.Healthy ∧ (Fintype.card V = 3 ∨ Fintype.card V = 5)) ∨ Same M seven

/-- If every single ban leaves at most `k` teams, the metagame had at most `k! + k + 1` teams. -/
def GeneralBound : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (M : Meta V) (k : ℕ),
    M.Healthy → M.Fragile k → Fintype.card V ≤ k.factorial + k + 1

/-- If every team beats exactly `2 * t + 1` teams, and every two teams have exactly `t` common
victims, then the metagame is healthy, has `4 * t + 3` teams, and every single ban leaves at most
`2 * t + 1` of them. -/
def BalancedExamples : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (M : Meta V) (t : ℕ),
    (∀ a, #{b | M.beats a b} = 2 * t + 1) →
    (∀ a b, a ≠ b → #{c | M.beats a c ∧ M.beats b c} = t) →
      Fintype.card V = 4 * t + 3 ∧ M.Healthy ∧ M.Fragile (2 * t + 1)

end MetaBan
