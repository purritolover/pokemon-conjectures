import MetaBan.Basic

open Finset

set_option linter.unusedSectionVars false

namespace MetaBan
variable {V : Type} [Fintype V] [DecidableEq V] {M : Meta V}

namespace Meta

/-- The teams a strategy uses. -/
noncomputable def supp (q : V → ℝ) : Finset V := univ.filter fun a => q a ≠ 0

theorem mem_supp {q : V → ℝ} {a : V} : a ∈ supp q ↔ q a ≠ 0 := by simp [supp]

/-- A probability vector multiplied by `N` that has integer entries has integer payoffs. -/
theorem pay_int {q : V → ℝ} {N : ℝ} (hN : ∀ a, ∃ z : ℤ, N * q a = z) (b : V) :
    ∃ z : ℤ, N * M.pay q b = z := by
  choose z hz using hN
  refine ⟨∑ a, z a * M.score a b, ?_⟩
  push_cast
  rw [pay, mul_sum]
  exact sum_congr rfl fun a _ => by rw [← mul_assoc, hz]

theorem IsOptimal.neg_one_le_pay {A : Finset V} {q : V → ℝ} (hq : M.IsOptimal A q) (b : V) :
    -1 ≤ M.pay q b := by
  rw [← hq.total, ← sum_neg_distrib, pay]
  refine sum_le_sum fun a _ => ?_
  have h1 : (-1 : ℝ) ≤ M.score a b := by exact_mod_cast (abs_le.1 (M.score_le a b)).1
  nlinarith [hq.nonneg a]

/-- After banning `v`, every remaining unused team scores at most `-1/N`. -/
theorem IsOptimal.one_le {v w : V} {q : V → ℝ} (hq : M.IsOptimal (univ.erase v) q) {N : ℝ}
    (hNpos : 0 < N) (hN : ∀ a, ∃ z : ℤ, N * q a = z) (hwv : w ≠ v) (hw : w ∉ supp q) :
    1 ≤ N * M.pay q w := by
  obtain ⟨z, hz⟩ := pay_int (M := M) hN w
  have h1 := hq.pay_nonneg (b := w) (by simp [hwv])
  have h2 := hq.pay_ne_zero (w := w) (by simpa [mem_supp] using hw)
  have h3 : 0 < N * M.pay q w := mul_pos hNpos (lt_of_le_of_ne h1 h2.symm)
  rw [hz] at h3 ⊢
  exact_mod_cast h3

/-- The teams that are neither banned nor used after the ban. -/
noncomputable def rest (v : V) (q : V → ℝ) : Finset V := (univ.erase v) \ supp q

theorem mem_rest {v w : V} {q : V → ℝ} : w ∈ rest v q ↔ w ≠ v ∧ w ∉ supp q := by
  simp [rest]

theorem supp_subset {A : Finset V} {q : V → ℝ} (hq : M.IsOptimal A q) : supp q ⊆ A := by
  intro a ha
  by_contra h
  exact mem_supp.1 ha (hq.allowed a h)

theorem card_rest {v : V} {q : V → ℝ} (hq : M.IsOptimal (univ.erase v) q) :
    #(rest v q) + #(supp q) + 1 = Fintype.card V := by
  rw [rest, card_sdiff_add_card_eq_card (supp_subset hq), card_erase_of_mem (mem_univ v),
    card_univ]
  have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  omega

theorem healthy_pay {p : V → ℝ} (hp : M.IsOptimal univ p) (hpos : ∀ a, 0 < p a) (b : V) :
    M.pay p b = 0 := hp.pay_eq_zero hp (hpos b).ne'

/-- Balance: what the unused teams lose is what the banned team would win back. -/
theorem balance {p : V → ℝ} (hp : M.IsOptimal univ p) (hpos : ∀ a, 0 < p a) {v : V}
    {q : V → ℝ} (hq : M.IsOptimal (univ.erase v) q) :
    ∑ w ∈ rest v q, p w * M.pay q w = p v * -M.pay q v := by
  have h0 : ∑ w, p w * M.pay q w = 0 := by
    rw [M.pay_skew]; simp [healthy_pay hp hpos]
  rw [← add_sum_erase _ _ (mem_univ v)] at h0
  have h1 : ∑ w ∈ rest v q, p w * M.pay q w = ∑ w ∈ univ.erase v, p w * M.pay q w := by
    refine sum_subset sdiff_subset fun w hw hw' => ?_
    have : w ∈ supp q := by
      by_contra h; exact hw' (mem_sdiff.2 ⟨hw, h⟩)
    rw [hq.pay_eq_zero hq (mem_supp.1 this), mul_zero]
  rw [h1]; linarith

/-- The main inequality. Ban a team `v` that the healthy metagame uses least. -/
theorem card_le {p : V → ℝ} (hp : M.IsOptimal univ p) (hpos : ∀ a, 0 < p a) {v : V}
    (hv : ∀ a, p v ≤ p a) {q : V → ℝ} (hq : M.IsOptimal (univ.erase v) q) {N : ℕ}
    (hNpos : 0 < N) (hN : ∀ a, ∃ z : ℤ, (N : ℝ) * q a = z) :
    Fintype.card V ≤ N + #(supp q) + 1 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hb := balance hp hpos hq
  have h1 : ∑ w ∈ rest v q, p v ≤ N * ∑ w ∈ rest v q, p w * M.pay q w := by
    rw [mul_sum]
    refine sum_le_sum fun w hw => ?_
    have h := hq.one_le hNr hN (mem_rest.1 hw).1 (mem_rest.1 hw).2
    nlinarith [hv w, hpos w]
  rw [hb, sum_const, nsmul_eq_mul] at h1
  have h2 := hq.neg_one_le_pay (b := v)
  have h3 : (#(rest v q) : ℝ) * p v ≤ N * p v := by nlinarith [mul_pos hNr (hpos v)]
  have h4 : #(rest v q) ≤ N := by exact_mod_cast le_of_mul_le_mul_right h3 (hpos v)
  have := card_rest hq
  omega

/-- The weights of an optimal strategy on `j` teams have a common denominator at most `j!`. -/
theorem IsOptimal.exists_denom {A : Finset V} {q : V → ℝ} (hq : M.IsOptimal A q) :
    ∃ N : ℕ, 0 < N ∧ N ≤ (#(supp q)).factorial ∧ ∀ a, ∃ z : ℤ, (N : ℝ) * q a = z := by
  obtain ⟨u, hu⟩ := hq.exists_ne
  have hus : u ∈ supp q := mem_supp.2 hu
  have hupos : 0 < q u := lt_of_le_of_ne (hq.nonneg u) (Ne.symm hu)
  set C := (supp q).erase u with hC
  have hodd : Odd #(supp q) := hq.odd
  have hcard : #C + 1 = #(supp q) := card_erase_add_one hus
  have hCe : Even #C := by
    rw [← hcard] at hodd; rcases hodd with ⟨m, hm⟩; exact ⟨m, by omega⟩
  -- the transpose of the score matrix
  set B : Matrix C C ℤ := Matrix.of fun b a : C => M.score a b with hB
  have hBd : B.det ≠ 0 := by
    have := M.det_ne_zero C hCe
    rw [← Matrix.det_transpose] at this
    exact this
  set r : C → ℤ := fun b => - M.score u b with hr
  set t : C → ℤ := Matrix.cramer B r with ht
  have hcr : B.mulVec t = B.det • r := Matrix.mulVec_cramer B r
  -- the integer vector `s` is proportional to `q`
  let s : V → ℤ := fun a => if h : a ∈ C then t ⟨a, h⟩ else if a = u then B.det else 0
  have hsu : s u = B.det := by simp [s, hC]
  have hsC : ∀ a : C, s a = t a := by intro a; simp [s]
  have hs0 : ∀ a, a ∉ supp q → s a = 0 := by
    intro a ha
    have h1 : a ≠ u := fun h => ha (h ▸ hus)
    have h2 : a ∉ C := fun h => ha (mem_of_mem_erase h)
    simp [s, h1, h2]
  have hqpay : ∀ b ∈ supp q, M.pay q b = 0 := fun b hb => hq.pay_eq_zero hq (mem_supp.1 hb)
  have hspay : ∀ b ∈ C, M.pay (fun a => (s a : ℝ)) b = 0 := by
    intro b hb
    have h1 : M.pay (fun a => (s a : ℝ)) b = ((∑ a, s a * M.score a b : ℤ) : ℝ) := by
      simp [pay]
    rw [h1]
    have h2 : ∑ a, s a * M.score a b = 0 := by
      rw [← sum_subset (subset_univ (supp q)) (by intro a _ ha; rw [hs0 a ha, zero_mul]),
        ← add_sum_erase _ _ hus, hsu, ← hC, ← sum_coe_sort]
      have h3 := congrFun hcr ⟨b, hb⟩
      simp only [Matrix.mulVec, dotProduct, hB, Matrix.of_apply, hr, Pi.smul_apply,
        smul_eq_mul] at h3
      have h4 : ∑ a : C, s a * M.score a b = ∑ a : C, M.score a b * t a :=
        sum_congr rfl fun a _ => by rw [hsC, mul_comm]
      rw [h4, h3]; ring
    rw [h2]; simp
  have hprop : ∀ a, (s a : ℝ) * q u - q a * B.det = 0 := by
    refine M.eq_zero_of_even C hCe (fun a => (s a : ℝ) * q u - q a * B.det) ?_ ?_
    · intro a ha
      by_cases hau : a = u
      · subst hau; simp only [hsu]; ring
      · have h1 : a ∉ supp q := fun h => ha (mem_erase.2 ⟨hau, h⟩)
        have h2 : q a = 0 := by simpa [mem_supp] using h1
        simp [hs0 a h1, h2]
    · intro b hb
      have : M.pay (fun a => (s a : ℝ) * q u - q a * B.det) b
          = q u * M.pay (fun a => (s a : ℝ)) b - B.det * M.pay q b := by
        simp only [pay, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun a _ => by ring
      rw [this, hspay b hb, hqpay b (mem_of_mem_erase hb)]; ring
  -- `N` is the sum of the absolute values of `s`
  have habs : ∀ a, (|s a| : ℝ) = |(B.det : ℝ)| / q u * q a := by
    intro a
    have h1 : (s a : ℝ) = q a * B.det / q u := by
      rw [eq_div_iff hu]; linarith [hprop a]
    rw [h1, abs_div, abs_mul, abs_of_pos hupos, abs_of_nonneg (hq.nonneg a)]; ring
  have hsum : ((∑ a, (s a).natAbs : ℕ) : ℝ) = |(B.det : ℝ)| / q u := by
    simp only [Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs, habs]
    rw [← mul_sum, hq.total, mul_one]
  have hle : ∀ a, (s a).natAbs ≤ (#C).factorial := by
    have key : ∀ D : Matrix C C ℤ, (∀ i j, |D i j| ≤ 1) → D.det.natAbs ≤ (#C).factorial := by
      intro D hD
      have := Matrix.det_le (abv := AbsoluteValue.abs) (x := (1 : ℤ)) (A := D) hD
      simp only [Fintype.card_coe, one_pow, nsmul_eq_mul, mul_one, AbsoluteValue.abs_apply]
        at this
      zify; exact_mod_cast this
    intro a
    by_cases ha : a ∈ C
    · have : s a = (B.updateCol ⟨a, ha⟩ r).det := by
        rw [hsC ⟨a, ha⟩, ht, Matrix.cramer_apply]
      rw [this]
      refine key _ fun i j => ?_
      rw [Matrix.updateCol_apply]
      split_ifs
      · simp only [hr, abs_neg]; exact M.score_le _ _
      · exact M.score_le _ _
    · by_cases hau : a = u
      · subst hau; rw [hsu]; exact key B fun i j => M.score_le _ _
      · simp [s, ha, hau]
  refine ⟨∑ a, (s a).natAbs, ?_, ?_, ?_⟩
  · have : (0 : ℝ) < ((∑ a, (s a).natAbs : ℕ) : ℝ) := by
      rw [hsum]; exact div_pos (abs_pos.2 (by exact_mod_cast hBd)) hupos
    exact_mod_cast this
  · rw [← sum_subset (subset_univ (supp q)) (by intro a _ ha; rw [hs0 a ha]; rfl)]
    refine (sum_le_card_nsmul _ _ _ fun a _ => hle a).trans ?_
    rw [← hcard, Nat.factorial_succ, smul_eq_mul]
  · intro a
    refine ⟨|s a|, ?_⟩
    rw [hsum, ← habs]; push_cast; rfl

theorem Healthy.card_pos (h : M.Healthy) : Nonempty V := by
  obtain ⟨p, hp, _⟩ := h
  obtain ⟨a, _⟩ := hp.exists_ne
  exact ⟨a⟩

end Meta

open Meta

theorem generalBound : GeneralBound := by
  intro V _ _ M k hH hF
  have := hH.card_pos
  obtain ⟨p, hp, hpos⟩ := hH
  obtain ⟨v, hv⟩ := Finite.exists_min p
  obtain ⟨q, hq, hk⟩ := hF v
  obtain ⟨N, hN0, hN1, hN2⟩ := hq.exists_denom
  have h1 := card_le hp hpos hv hq hN0 hN2
  have hk' : #(supp q) ≤ k := hk
  have := Nat.factorial_le hk'
  omega

theorem optimalExistsUnique : OptimalExistsUnique := by
  intro V _ _ M A hA
  obtain ⟨p, hp⟩ := M.exists_optimal A hA
  exact ⟨p, hp, fun q hq => hq.unique hp⟩

end MetaBan
