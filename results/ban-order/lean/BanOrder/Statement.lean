import Mathlib

/-!
# Does the order of bans matter?

Definitions and statements. The proofs are in the other files.

A metagame is a finite set of elements with a win probability for every pairing and a fixed
usage weight for every element. A format is the set of legal elements. An element is too strong
in a format if its average win rate against the *other* legal elements, weighted by usage, is
above a cutoff `θ`.
-/

open Finset

namespace BanOrder

/-- Win probabilities (`w x y` is the chance that `x` beats `y`) and usage weights. -/
structure Meta (V : Type) where
  w : V → V → ℝ
  use : V → ℝ
  nonneg : ∀ x y, 0 ≤ w x y
  pair : ∀ x y, w x y + w y x = 1
  use_pos : ∀ x, 0 < use x

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The average win rate of `x` against the other elements of `L`, weighted by usage.
(If there are no others, Lean's `0 / 0 = 0` makes this `0`.) -/
noncomputable def Meta.winRate (M : Meta V) (L : Finset V) (x : V) : ℝ :=
  (∑ y ∈ L.erase x, M.use y * M.w x y) / ∑ y ∈ L.erase x, M.use y

/-- `x` is legal in `L` and its average win rate there is above the cutoff. -/
def Meta.TooStrong (M : Meta V) (θ : ℝ) (L : Finset V) (x : V) : Prop :=
  x ∈ L ∧ θ < M.winRate L x

/-- A ban: remove one element that is too strong. -/
def Meta.Ban (M : Meta V) (θ : ℝ) (L L' : Finset V) : Prop :=
  ∃ x, M.TooStrong θ L x ∧ L' = L.erase x

/-- A successful retest: return one banned element that is not too strong once it is back. -/
def Meta.Unban (M : Meta V) (θ : ℝ) (L L' : Finset V) : Prop :=
  ∃ x, x ∉ L ∧ ¬ M.TooStrong θ (insert x L) x ∧ L' = insert x L

/-- One decision of the council. -/
def Meta.Step (M : Meta V) (θ : ℝ) (L L' : Finset V) : Prop :=
  M.Ban θ L L' ∨ M.Unban θ L L'

/-- A ban of a strongest legal element: no legal element has a higher win rate. -/
def Meta.BanStrongest (M : Meta V) (θ : ℝ) (L L' : Finset V) : Prop :=
  ∃ x, M.TooStrong θ L x ∧ (∀ y ∈ L, M.winRate L y ≤ M.winRate L x) ∧ L' = L.erase x

/-- Nothing legal is too strong, and every single retest fails. -/
def Meta.Final (M : Meta V) (θ : ℝ) (L : Finset V) : Prop :=
  ∀ L', ¬ M.Step θ L L'

/-- **1.** With the cutoff at exactly one half there is at most one final format. If there is one,
then from every format some decision leads one step closer to it. -/
def ZeroTolerance : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (M : Meta V) (S : Finset V), M.Final (1 / 2) S →
    (∀ S', M.Final (1 / 2) S' → S' = S) ∧
    ∀ L, L ≠ S → ∃ L', M.Step (1 / 2) L L' ∧ #(symmDiff L' S) + 1 = #(symmDiff L S)

/-- **2.** For any cutoff of at least one half, two different final formats have an element in
common, and the usage they do not share is unbalanced. With equal usage, if `a` elements are only
in the first and `b` only in the second, then `(a - b)² > a + b`. -/
def Gap : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (M : Meta V) (θ : ℝ) (S S' : Finset V), 1 / 2 ≤ θ →
    M.Final θ S → M.Final θ S' → S ≠ S' →
    (S ∩ S').Nonempty ∧
    ∑ x ∈ S \ S', M.use x ^ 2 + ∑ x ∈ S' \ S, M.use x ^ 2 <
      (∑ x ∈ S \ S', M.use x - ∑ x ∈ S' \ S, M.use x) ^ 2 ∧
    ((∀ x, M.use x = 1) →
      (#(S \ S') : ℤ) + #(S' \ S) < ((#(S \ S') : ℤ) - #(S' \ S)) ^ 2)

/-- **3.** The inequality in `Gap` is the only restriction on the two numbers. -/
def GapSharp : Prop :=
  ∀ (θ : ℝ), 1 / 2 < θ → θ < 1 → ∀ a b : ℕ, (a : ℤ) + b < ((a : ℤ) - b) ^ 2 →
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (M : Meta V) (S S' : Finset V),
      (∀ x, M.use x = 1) ∧ M.Final θ S ∧ M.Final θ S' ∧ #(S \ S') = a ∧ #(S' \ S) = b

/-- **4.** For any cutoff strictly between one half and one and any `n`, there is a metagame that
a single ban turns into a final format, while always banning a strongest element leads to a
final format with at least `n` bans. -/
def StrongestFirst : Prop :=
  ∀ (θ : ℝ), 1 / 2 < θ → θ < 1 → ∀ n : ℕ,
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (M : Meta V) (c : V) (S : Finset V),
      (∀ x, M.use x = 1) ∧ M.TooStrong θ univ c ∧ M.Final θ (univ.erase c) ∧
      Relation.ReflTransGen (M.BanStrongest θ) univ S ∧ M.Final θ S ∧ n ≤ #Sᶜ

/-- **5.** The same gap, where moreover no package of fewer than `n` simultaneous changes that
brings anything back repairs the bad format: something legal is always too strong afterwards. -/
def SmallPackagesFail : Prop :=
  ∀ (θ : ℝ), 1 / 2 < θ → θ < 1 → ∀ n : ℕ,
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (M : Meta V) (c : V) (S : Finset V),
      (∀ x, M.use x = 1) ∧ M.TooStrong θ univ c ∧ M.Final θ (univ.erase c) ∧
      Relation.ReflTransGen (M.Ban θ) univ S ∧ M.Final θ S ∧ n ≤ #Sᶜ ∧
      ∀ L, (L \ S).Nonempty → #(symmDiff L S) < n → ∃ x, M.TooStrong θ L x

/-- **6.** For any cutoff from one half up to one, there are three elements for which no format is
final, so bans and retests never end. -/
def EndlessLoop : Prop :=
  ∀ (θ : ℝ), 1 / 2 ≤ θ → θ < 1 →
    ∃ M : Meta (Fin 3), (∀ x, M.use x = 1) ∧ ∀ L, ¬ M.Final θ L

end BanOrder
