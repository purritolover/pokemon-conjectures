import Retest.Cap

open Finset
namespace Retest

/-- suspect, field, untried teams -/
abbrev W (n : ℕ) := Unit ⊕ Fin n ⊕ Fin n

/-- `e` is what the suspect scores against the untried teams, minus one half. -/
noncomputable def tab (n : ℕ) (a b e : ℝ) : W n → W n → ℝ
  | .inl _, .inl _ => 1 / 2
  | .inl _, .inr (.inl _) => a
  | .inl _, .inr (.inr _) => 1 / 2 + e
  | .inr (.inl _), .inl _ => 1 - a
  | .inr (.inl _), .inr (.inl _) => 1 / 2
  | .inr (.inl _), .inr (.inr _) => 1 / 2 + b
  | .inr (.inr _), .inl _ => 1 / 2 - e
  | .inr (.inr _), .inr (.inl _) => 1 / 2 - b
  | .inr (.inr _), .inr (.inr _) => 1 / 2

noncomputable def mt (n : ℕ) (a b e : ℝ) (ha : 1 / 2 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1 / 4)
    (he : -(1 / 2) ≤ e) (he1 : e ≤ 1 / 2) : Meta (W n) where
  w := tab n a b e
  nonneg := by rintro (i | i | i) (j | j | j) <;> simp only [tab] <;> linarith
  pair := by rintro (i | i | i) (j | j | j) <;> simp only [tab] <;> linarith

theorem sameTestOppositeTruth : SameTestOppositeTruth := by
  intro a g ε ha ha1 hg hg1 hε
  obtain ⟨b, hb, hb1, hbε⟩ : ∃ b : ℝ, 0 < b ∧ b ≤ 1 / 4 ∧ b ≤ ε * g :=
    ⟨min (1 / 4) (ε * g), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have n0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hn' : 1 < n * ε := by rwa [div_lt_iff₀ hε] at hn
  let M := mt n a b (a - 1 / 2) ha ha1 hb hb1 (by linarith) (by linarith)
  let M' := mt n a b (-g) ha ha1 hb hb1 (by linarith) (by linarith)
  let C : Finset (W n) := univ.map ((Function.Embedding.inr).trans .inr)
  have mC : ∀ i : W n, i ∈ C ↔ ∃ k, i = .inr (.inr k) := by
    intro i; simp only [C, mem_map, mem_univ, true_and]
    exact ⟨fun ⟨k, h⟩ => ⟨k, h.symm⟩, fun ⟨k, h⟩ => ⟨k, h.symm⟩⟩
  let q : W n → ℝ := fun | .inr (.inl _) => 1 / n | _ => 0
  have hq : IsMix q := by
    constructor
    · rintro (i | i | i) <;> simp [q]
    · simp [q, n0.ne']
  have old : ∀ e h1 h2, (∃ p, (mt n a b e ha ha1 hb hb1 h1 h2).Settled (univ.erase (.inl ())) p ∧
        ∀ i, i ≠ .inl () → i ∉ C → 0 < p i) ∧
      (∀ p, (mt n a b e ha ha1 hb hb1 h1 h2).Settled (univ.erase (.inl ())) p → ∀ i ∈ C, p i = 0) ∧
      (∀ i, i ≠ .inl () → i ∉ C → (mt n a b e ha ha1 hb hb1 h1 h2).w (.inl ()) i = a) := by
    intro e h1 h2
    have rq : ∀ j : W n, (mt n a b e ha ha1 hb hb1 h1 h2).rate q j
        = tab n a b e (.inr (.inl ⟨0, by exact_mod_cast n0⟩)) j := by
      rintro (j | j | j) <;> simp [Meta.rate, mt, q, tab] <;> field_simp
    refine ⟨⟨q, ⟨hq, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · rintro (i | i | i) hi <;> simp_all [q]
    · rintro (j | j | j) hj
      · simp at hj
      · rw [rq]; simp [tab]
      · rw [rq]; simp only [tab]; linarith
    · rintro (i | i | i) hi hi'
      · exact absurd rfl hi
      · simp only [q]; positivity
      · exact absurd ((mC _).2 ⟨i, rfl⟩) hi'
    · intro p hp i hi
      have h := settled_mix _ hp hq (by rintro (i | i | i) hi <;> simp_all [q])
      have px : p (.inl ()) = 0 := hp.2.1 _ (by simp)
      have tot := hp.1.2
      simp only [rq, Fintype.sum_sum_type, univ_unique, PUnit.default_eq_unit, sum_singleton, px,
        tab, ← sum_mul, zero_add, zero_mul] at h tot
      have h0 : ∑ i : Fin n, p (.inr (.inr i)) ≤ 0 := by nlinarith
      obtain ⟨k, rfl⟩ := (mC i).1 hi
      have := single_le_sum (f := fun i : Fin n => p (.inr (.inr i)))
        (fun i _ => hp.1.1 _) (mem_univ k)
      exact le_antisymm (this.trans h0) (hp.1.1 _)
    · rintro (i | i | i) hi hi'
      · exact absurd rfl hi
      · rfl
      · exact absurd ((mC _).2 ⟨i, rfl⟩) hi'
  refine ⟨W n, inferInstance, inferInstance, M, M', .inl (), C, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [mC]
  · rintro (i | i | i) (j | j | j) h1 h2 <;> try rfl
    · exact absurd ⟨rfl, (mC _).2 ⟨j, rfl⟩⟩ h1
    · exact absurd ⟨rfl, (mC _).2 ⟨i, rfl⟩⟩ h2
  · rintro N (rfl | rfl)
    · exact old _ _ _
    · exact old _ _ _
  · intro i hi
    obtain ⟨k, rfl⟩ := (mC i).1 hi
    constructor <;> simp only [M, M', mt, tab] <;> ring
  · intro p hp
    have hx : IsMix (Pi.single (.inl ()) 1 : W n → ℝ) := by
      refine ⟨fun i => ?_, by simp⟩
      by_cases hi : i = .inl ()
      · subst hi; simp
      · simp [hi]
    have h := settled_mix _ hp hx (by simp)
    have rx : ∀ j, M.rate (Pi.single (.inl ()) 1) j = tab n a b (a - 1 / 2) (.inl ()) j := by
      intro j; simp [Meta.rate, M, mt, Pi.single_apply]
    have tot := hp.1.2
    simp only [rx, Fintype.sum_sum_type, univ_unique, PUnit.default_eq_unit, sum_singleton,
      tab, ← sum_mul] at h tot
    have h1 : 0 ≤ ∑ i : Fin n, p (.inr (.inl i)) := sum_nonneg fun i _ => hp.1.1 _
    have h2 : 0 ≤ ∑ i : Fin n, p (.inr (.inr i)) := sum_nonneg fun i _ => hp.1.1 _
    nlinarith
  · intro p hp
    let c : W n → ℝ := fun | .inr (.inr _) => 1 / n | _ => 0
    have hc : M'.Answers {.inl ()} c g b := by
      have rc : ∀ j : W n, M'.rate c j
          = tab n a b (-g) (.inr (.inr ⟨0, by exact_mod_cast n0⟩)) j := by
        rintro (j | j | j) <;> simp [Meta.rate, M', mt, c, tab] <;> field_simp
      refine ⟨⟨by rintro (i | i | i) <;> simp [c], by simp [c, n0.ne']⟩, ?_, ?_⟩
      · intro j hj; rw [mem_singleton] at hj; subst hj; rw [rc]; simp only [tab]; linarith
      · rintro (j | j | j) hj <;> rw [rc] <;> simp only [tab]
        · simp at hj
        · exact le_rfl
        · linarith
    have h := answerCapsUsage _ M' _ c g b hg hb.le hc p hp
    rw [sum_singleton] at h
    refine h.trans ?_
    rw [div_le_iff₀ (by linarith)]; nlinarith
  · -- shares: suspect `b`, field `g`, untried `a - 1/2`, divided by the total
    set D := a - 1 / 2 + b + g with hD
    have D0 : 0 < D := by linarith
    let p : W n → ℝ := fun
      | .inl _ => b / D
      | .inr (.inl _) => g / D / n
      | .inr (.inr _) => (a - 1 / 2) / D / n
    have hs : b / D + g / D + (a - 1 / 2) / D = 1 := by field_simp; rw [hD]; ring
    have small : ∀ y, 0 ≤ y → y ≤ D → y / D / n < ε := by
      intro y _ hy
      have : y / D ≤ 1 := (div_le_one D0).2 hy
      rw [div_lt_iff₀ n0]; linarith
    refine ⟨p, ⟨⟨?_, ?_⟩, by simp, ?_⟩, ?_⟩
    · rintro (i | i | i) <;> simp only [p] <;> apply_rules [div_nonneg] <;> linarith
    · simp only [Fintype.sum_sum_type, p, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        univ_unique, card_singleton, Nat.cast_one, one_mul, mul_div_cancel₀ _ n0.ne']
      linarith
    · rintro (j | j | j) _ <;>
        simp only [Meta.rate, M', mt, tab, Fintype.sum_sum_type, p, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul, univ_unique, card_singleton, Nat.cast_one, one_mul,
          ← mul_assoc, mul_div_cancel₀ _ n0.ne'] <;>
        apply le_of_eq <;> field_simp <;> rw [hD] <;> ring
    · rintro (i | i | i) <;> simp only [p]
      · refine ⟨by positivity, ?_⟩
        rw [div_lt_iff₀ D0]; nlinarith
      · exact ⟨by positivity, small _ hg.le (by linarith)⟩
      · exact ⟨div_pos (div_pos (by linarith) D0) n0, small _ (by linarith) (by linarith)⟩

end Retest
