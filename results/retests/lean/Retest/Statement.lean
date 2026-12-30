import Mathlib

/-!
# When can a suspect test be trusted?

Definitions and statements. The proofs are in the other files.

The players choose whole teams. `T` is the set of teams that contain the suspect. A mix of teams is
settled if no team beats it on average. The suspect's settled usage is its total share in a settled mix.
-/

open Finset

namespace Retest

/-- `w i j` is the chance that team `i` beats team `j`. -/
structure Meta (V : Type) where
  w : V → V → ℝ
  nonneg : ∀ i j, 0 ≤ w i j
  pair : ∀ i j, w i j + w j i = 1

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The shares of a mix are nonnegative and add up to one. -/
def IsMix (p : V → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- How often the mix `p` beats team `j`. -/
def Meta.rate (M : Meta V) (p : V → ℝ) (j : V) : ℝ := ∑ i, p i * M.w i j

/-- `p` is a settled mix when exactly the teams in `L` are legal: it uses only legal teams, and
no legal team beats it more than half the time. -/
def Meta.Settled (M : Meta V) (L : Finset V) (p : V → ℝ) : Prop :=
  IsMix p ∧ (∀ i, i ∉ L → p i = 0) ∧ ∀ j ∈ L, 1 / 2 ≤ M.rate p j

/-- The mix `c` answers the suspect: it beats every team with the suspect at least `1/2 + g` of
the time, and every other team at least `1/2 - b` of the time. -/
def Meta.Answers (M : Meta V) (T : Finset V) (c : V → ℝ) (g b : ℝ) : Prop :=
  IsMix c ∧ (∀ j ∈ T, 1 / 2 + g ≤ M.rate c j) ∧ ∀ j ∉ T, 1 / 2 - b ≤ M.rate c j

/-- **1.** One answer caps the suspect's share of every settled mix. How well the suspect does
against anything else does not matter. -/
def AnswerCapsUsage : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (M : Meta V) (T : Finset V) (c : V → ℝ) (g b : ℝ),
    0 < g → 0 ≤ b → M.Answers T c g b →
    ∀ p, M.Settled univ p → ∑ i ∈ T, p i ≤ b / (b + g)

/-- **2.** Such a cap is always there to be found: if the suspect's share is below `u` in every
settled mix, then some answer proves that it is at most `u`. -/
def AnswerExists : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (M : Meta V) (T : Finset V) (u : ℝ),
    0 < u → u < 1 → (∀ p, M.Settled univ p → ∑ i ∈ T, p i < u) →
    ∃ c g b, 0 < g ∧ 0 ≤ b ∧ M.Answers T c g b ∧ b / (b + g) ≤ u

/-- **3.** Take any early win rate `a` above one half, any edge `g > 0`, however small, and any
`ε > 0`. There are two metagames with a suspect `x` and a set `C` of teams that nobody uses while `x` is banned, such that

* the two agree on every matchup except those between `x` and `C`;
* there is a settled mix without `x` that uses every team outside `C` and `x`, and no settled mix
  without `x` uses `C`;
* `x` beats every team outside `C` exactly `a` of the time, in both;
* in the first, `x` also beats every team in `C` exactly `a` of the time, and it takes over completely: every settled mix is all `x`;
* in the second, every team in `C` beats `x` exactly `1/2 + g` of the time, `x` has share at most `ε` in every settled mix, and some settled mix uses every team, each
  with share less than `ε`. -/
def SameTestOppositeTruth : Prop :=
  ∀ a g ε : ℝ, 1 / 2 < a → a ≤ 1 → 0 < g → g ≤ 1 / 2 → 0 < ε →
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (M M' : Meta V) (x : V) (C : Finset V),
      x ∉ C ∧
      (∀ i j, ¬ (i = x ∧ j ∈ C) → ¬ (j = x ∧ i ∈ C) → M.w i j = M'.w i j) ∧
      (∀ N ∈ ({M, M'} : Set (Meta V)),
        (∃ p, N.Settled (univ.erase x) p ∧ ∀ i, i ≠ x → i ∉ C → 0 < p i) ∧
        (∀ p, N.Settled (univ.erase x) p → ∀ i ∈ C, p i = 0) ∧
        (∀ i, i ≠ x → i ∉ C → N.w x i = a)) ∧
      (∀ i ∈ C, M.w x i = a ∧ M'.w i x = 1 / 2 + g) ∧
      (∀ p, M.Settled univ p → p x = 1) ∧
      (∀ p, M'.Settled univ p → p x ≤ ε) ∧
      ∃ p, M'.Settled univ p ∧ ∀ i, 0 < p i ∧ p i < ε

/-- Win rates for three teams: `0` has the suspect, `1` is a standard team, and `2` is the same
team with a tweak. The suspect beats the standard team `a` of the time. The tweaked team beats the
suspect `1/2 + g` of the time, and pays for it by beating the standard team only `1/2 - b`. -/
noncomputable def tweakTable (a g b : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![1 / 2, a, 1 / 2 - g], ![1 - a, 1 / 2, 1 / 2 + b], ![1 / 2 + g, 1 / 2 - b, 1 / 2]]

/-- **4.** With such a tweak, the suspect has the same share `s₀ = b / (b + g + (a - 1/2))` in every
settled mix. Before anyone has the tweak, when the suspect's share is `s` and all other
teams are standard, the tweak does better than the standard team exactly when `s > s₀`. -/
def TweakPaysOnlyAfterOvershoot : Prop :=
  ∀ (a g b : ℝ) (M : Meta (Fin 3)), 1 / 2 < a → 0 < g → 0 < b → M.w = tweakTable a g b →
    (∃ p, M.Settled univ p) ∧
    (∀ p, M.Settled univ p → p 0 = b / (b + g + (a - 1 / 2))) ∧
    ∀ s : ℝ,
      (s * M.w 1 0 + (1 - s) * M.w 1 1 < s * M.w 2 0 + (1 - s) * M.w 2 1 ↔
        b / (b + g + (a - 1 / 2)) < s)

end Retest
