import MetaBan.Seven

open Finset

set_option linter.unusedSectionVars false

namespace MetaBan
variable {V : Type} [Fintype V] [DecidableEq V] {M : Meta V}

namespace Meta

/-- An optimal strategy on three teams uses each of them a third of the time. -/
theorem IsOptimal.third {A : Finset V} {q : V → ℝ} (hq : M.IsOptimal A q) (h3 : #(supp q) = 3)
    {a : V} (ha : a ∈ supp q) : q a = 1 / 3 := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hs⟩ := card_eq_three.1 h3
  have hoff : ∀ a, a ∉ supp q → q a = 0 := by intro a ha; simpa [mem_supp] using ha
  have hsum : ∀ f : V → ℝ, ∑ a, q a * f a = q x * f x + q y * f y + q z * f z := by
    intro f
    rw [← sum_subset (subset_univ (supp q)) (by intro a _ ha; rw [hoff a ha, zero_mul]), hs,
      sum_insert (by simp [hxy, hxz]), sum_insert (by simp [hyz]), sum_singleton]
    ring
  have ht := hsum fun _ => 1
  simp only [mul_one, hq.total] at ht
  have hp : ∀ b ∈ supp q, q x * M.score x b + q y * M.score y b + q z * M.score z b = 0 := by
    intro b hb
    rw [← hsum fun a => (M.score a b : ℝ)]
    exact hq.pay_eq_zero hq (mem_supp.1 hb)
  have hx := hp x (by simp [hs])
  have hy := hp y (by simp [hs])
  have hz := hp z (by simp [hs])
  have pos : ∀ b ∈ supp q, 0 < q b := fun b hb =>
    lt_of_le_of_ne (hq.nonneg b) (Ne.symm (mem_supp.1 hb))
  have px := pos x (by simp [hs])
  have py := pos y (by simp [hs])
  have pz := pos z (by simp [hs])
  rw [M.score_self] at hx hy hz
  rw [M.score_skew x y, M.score_skew x z] at hx
  rw [M.score_skew y z] at hy
  have hgoal : q x = 1 / 3 ∧ q y = 1 / 3 ∧ q z = 1 / 3 := by
    rcases M.score_cases hxy with h1 | h1 <;> rcases M.score_cases hxz with h2 | h2 <;>
      rcases M.score_cases hyz with h3 | h3 <;> rw [h1, h2] at hx <;> rw [h1, h3] at hy <;>
      rw [h2, h3] at hz <;> push_cast at hx hy hz <;>
      first
        | (exfalso; linarith)
        | (refine ⟨?_, ?_, ?_⟩ <;> linarith)
  rw [hs] at ha
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  exacts [hgoal.1, hgoal.2.1, hgoal.2.2]

theorem IsOptimal.eq_even {A : Finset V} {q : V → ℝ} (hq : M.IsOptimal A q)
    (h3 : #(supp q) = 3) : q = even (supp q) := by
  ext a
  by_cases ha : a ∈ supp q
  · rw [hq.third h3 ha]; simp [even, ha, h3]
  · have : q a = 0 := by simpa [mem_supp] using ha
    simp [even, ha, this]

theorem IsOptimal.three_int {A : Finset V} {q : V → ℝ} (hq : M.IsOptimal A q)
    (h3 : #(supp q) = 3) : ∀ a, ∃ z : ℤ, ((3 : ℕ) : ℝ) * q a = z := by
  intro a
  by_cases ha : a ∈ supp q
  · exact ⟨1, by rw [hq.third h3 ha]; norm_num⟩
  · have : q a = 0 := by simpa [mem_supp] using ha
    exact ⟨0, by simp [this]⟩

theorem IsOptimal.one_int {A : Finset V} {q : V → ℝ} (hq : M.IsOptimal A q)
    (h1 : #(supp q) = 1) : ∀ a, ∃ z : ℤ, ((1 : ℕ) : ℝ) * q a = z := by
  obtain ⟨u, hu⟩ := card_eq_one.1 h1
  have hoff : ∀ a, a ≠ u → q a = 0 := by
    intro a ha
    have : a ∉ supp q := by rw [hu]; simpa using ha
    simpa [mem_supp] using this
  have ht := hq.total
  rw [sum_eq_single u (fun a _ h => hoff a h) (by simp)] at ht
  intro a
  by_cases ha : a = u
  · subst ha; exact ⟨1, by simp [ht]⟩
  · exact ⟨0, by simp [hoff a ha]⟩

/-- The equality case of the main inequality. -/
theorem tight {p : V → ℝ} (hp : M.IsOptimal univ p) (hpos : ∀ a, 0 < p a)
    (hcard : Fintype.card V = 7) {v : V} (hv : ∀ a, p v ≤ p a) {q : V → ℝ}
    (hq : M.IsOptimal (univ.erase v) q) (h3 : #(supp q) = 3) :
    (∀ a ∈ supp q, M.beats v a = true) ∧ (∀ w ∈ rest v q, 3 * M.pay q w = 1) ∧
      ∀ a, p a = p v := by
  have hr : #(rest v q) = 3 := by have := card_rest hq; omega
  have hone : ∀ w ∈ rest v q, 1 ≤ 3 * M.pay q w := by
    intro w hw
    have := hq.one_le (N := ((3 : ℕ) : ℝ)) (by norm_num) (hq.three_int h3) (mem_rest.1 hw).1
      (mem_rest.1 hw).2
    simpa using this
  have hb := balance hp hpos hq
  have hlow := hq.neg_one_le_pay (b := v)
  have hterm : ∀ w ∈ rest v q, p v ≤ p w * (3 * M.pay q w) := by
    intro w hw; nlinarith [hone w hw, hv w, hpos w]
  have hsum : ∑ w ∈ rest v q, p w * (3 * M.pay q w) = 3 * (p v * -M.pay q v) := by
    rw [← hb, mul_sum]; exact sum_congr rfl fun w _ => by ring
  have hconst : ∑ w ∈ rest v q, p v = 3 * p v := by simp [hr]
  have hle : 3 * p v ≤ 3 * (p v * -M.pay q v) := by
    rw [← hconst, ← hsum]; exact sum_le_sum hterm
  have hpay : M.pay q v = -1 := by
    apply le_antisymm _ hlow
    nlinarith [hpos v]
  have heq : ∀ w ∈ rest v q, p v = p w * (3 * M.pay q w) := by
    apply (sum_eq_sum_iff_of_le hterm).1
    rw [hconst, hsum, hpay]; ring
  have hbeats : ∀ a ∈ supp q, M.beats v a = true := by
    have h0 : ∑ a, q a * (1 + (M.score a v : ℝ)) = 0 := by
      have : ∑ a, q a * (1 + (M.score a v : ℝ)) = ∑ a, q a + M.pay q v := by
        rw [pay, ← sum_add_distrib]; exact sum_congr rfl fun a _ => by ring
      rw [this, hq.total, hpay]; ring
    have hnn : ∀ a, (0 : ℝ) ≤ 1 + M.score a v := by
      intro a
      have : (-1 : ℝ) ≤ M.score a v := by exact_mod_cast (abs_le.1 (M.score_le a v)).1
      linarith
    intro a ha
    have h1 := (sum_eq_zero_iff_of_nonneg fun a _ => mul_nonneg (hq.nonneg a) (hnn a)).1 h0 a
      (mem_univ a)
    have h2 := (mul_eq_zero.1 h1).resolve_left (mem_supp.1 ha)
    have h4 : M.score a v = -1 := by
      have : (M.score a v : ℝ) = -1 := by linarith
      exact_mod_cast this
    rw [← M.score_eq_one, M.score_skew a v, h4]; rfl
  refine ⟨hbeats, fun w hw => ?_, ?_⟩
  · nlinarith [hone w hw, hv w, hpos w, hpos v, heq w hw]
  · have hrw : ∀ w ∈ rest v q, p w ≤ p v := by
      intro w hw; nlinarith [hone w hw, hpos w, heq w hw]
    have hsplit : ∀ f : V → ℝ, ∑ a, f a = f v + ∑ a ∈ supp q, f a + ∑ a ∈ rest v q, f a := by
      intro f
      rw [← add_sum_erase _ _ (mem_univ v), ← sum_sdiff (supp_subset hq), rest]; ring
    have h0 : M.pay p v = 0 := healthy_pay hp hpos v
    rw [pay, hsplit, M.score_self] at h0
    have h1 : ∑ a ∈ supp q, p a * (M.score a v : ℝ) = - ∑ a ∈ supp q, p a := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun a ha => ?_
      rw [M.score_skew v a, M.score_eq_one.2 (hbeats a ha)]; simp
    have h2 : ∑ a ∈ rest v q, p a * (M.score a v : ℝ) ≤ ∑ a ∈ rest v q, p v := by
      refine sum_le_sum fun a ha => ?_
      have : (M.score a v : ℝ) ≤ 1 := by exact_mod_cast (abs_le.1 (M.score_le a v)).2
      nlinarith [hrw a ha, hpos a]
    have h4 : ∑ a ∈ rest v q, p a ≤ ∑ a ∈ rest v q, p v := sum_le_sum hrw
    have h5 : ∑ a, (p a - p v) ≤ 0 := by
      rw [sum_sub_distrib, hsplit p]
      simp only [sum_const, card_univ, hcard, nsmul_eq_mul]
      rw [hconst] at h2 h4
      rw [h1] at h0
      push_cast at h0 ⊢
      linarith
    have h6 := (sum_eq_zero_iff_of_nonneg fun a _ => sub_nonneg.2 (hv a)).1
      (le_antisymm h5 (sum_nonneg fun a _ => sub_nonneg.2 (hv a)))
    intro a; linarith [h6 a (mem_univ a)]

theorem supp_card_cases {v : V} {q : V → ℝ} (hq : M.IsOptimal (univ.erase v) q)
    (hk : #(supp q) ≤ 3) : #(supp q) = 1 ∨ #(supp q) = 3 := by
  have : Odd #(supp q) := hq.odd
  rcases this with ⟨m, hm⟩; omega

/-- With seven teams, every ban must leave exactly three teams. -/
theorem supp_eq_three {p : V → ℝ} (hp : M.IsOptimal univ p) (hpos : ∀ a, 0 < p a)
    (hcard : Fintype.card V = 7) {v : V} (hv : ∀ a, p v ≤ p a) {q : V → ℝ}
    (hq : M.IsOptimal (univ.erase v) q) (hk : #(supp q) ≤ 3) : #(supp q) = 3 := by
  rcases supp_card_cases hq hk with h | h
  · have := card_le hp hpos hv hq one_pos (hq.one_int h)
    omega
  · exact h

theorem balanced_of_seven {p : V → ℝ} (hp : M.IsOptimal univ p) (hpos : ∀ a, 0 < p a)
    (hF : M.Fragile 3) (hcard : Fintype.card V = 7) :
    (∀ a, #{b | M.beats a b} = 3) ∧
      ∀ a b, a ≠ b → #{c | M.beats a c ∧ M.beats b c} = 1 := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨v₀, hv₀⟩ := Finite.exists_min p
  have huni : ∀ a b, p a = p b := by
    obtain ⟨q, hq, hk⟩ := hF v₀
    have := (tight hp hpos hcard hv₀ hq (supp_eq_three hp hpos hcard hv₀ hq hk)).2.2
    intro a b; rw [this a, this b]
  have hdeg : ∀ a, #{b | M.beats a b} = 3 := by
    intro b
    have h0 := healthy_pay hp hpos b
    have h1 : p b * ((∑ a, M.score a b : ℤ) : ℝ) = 0 := by
      rw [← h0, pay]; push_cast; rw [mul_sum]
      exact sum_congr rfl fun a _ => by rw [huni a b]
    have h2 : ∑ a, M.score a b = 0 := by
      exact_mod_cast (mul_eq_zero.1 h1).resolve_left (hpos b).ne'
    rw [sum_score] at h2
    have h3 := card_split (M := M) univ b
    rw [card_erase_of_mem (mem_univ b), card_univ, hcard] at h3
    omega
  refine ⟨hdeg, fun v w hvw => ?_⟩
  obtain ⟨q, hq, hk⟩ := hF v
  have hv : ∀ a, p v ≤ p a := fun a => (huni v a).le
  have h3 := supp_eq_three hp hpos hcard hv hq hk
  obtain ⟨hb, hr, -⟩ := tight hp hpos hcard hv hq h3
  have hS : supp q = ({b | M.beats v b} : Finset V) :=
    eq_of_subset_of_card_le (fun a ha => by simp [hb a ha]) (by rw [hdeg, h3])
  have hpay : 3 * M.pay q w = ((∑ a ∈ supp q, M.score a w : ℤ) : ℝ) := by
    conv_lhs => rw [hq.eq_even h3]
    rw [pay_even, h3]; push_cast; ring
  rw [← filter_filter, ← hS]
  have h4 := card_split (M := M) (supp q) w
  by_cases hw : w ∈ supp q
  · have h5 : ∑ a ∈ supp q, M.score a w = 0 := by
      rw [hq.pay_eq_zero hq (mem_supp.1 hw), mul_zero] at hpay
      exact_mod_cast hpay.symm
    rw [sum_score] at h5
    rw [card_erase_of_mem hw, h3] at h4
    omega
  · have h5 : ∑ a ∈ supp q, M.score a w = 1 := by
      rw [hr w (mem_rest.2 ⟨hvw.symm, hw⟩)] at hpay
      exact_mod_cast hpay.symm
    rw [sum_score] at h5
    rw [erase_eq_of_notMem hw, h3] at h4
    omega

theorem healthy_odd (h : M.Healthy) : Odd (Fintype.card V) := by
  obtain ⟨p, hp, hpos⟩ := h
  have := hp.odd
  rwa [filter_true_of_mem fun a _ => (hpos a).ne', card_univ] at this

/-- With at most five teams, every ban leaves at most three. -/
theorem fragile_small (h : Fintype.card V = 3 ∨ Fintype.card V = 5) : M.Fragile 3 := by
  intro v
  have hc : #(univ.erase v) + 1 = Fintype.card V := by
    rw [card_erase_add_one (mem_univ v), card_univ]
  obtain ⟨q, hq⟩ := M.exists_optimal (univ.erase v) (card_pos.1 (by omega))
  refine ⟨q, hq, ?_⟩
  have h1 : #(supp q) ≤ #(univ.erase v) := card_le_card (supp_subset hq)
  have h2 : Odd #(supp q) := hq.odd
  change #(supp q) ≤ 3
  rcases h2 with ⟨m, hm⟩; omega

end Meta

open Meta

theorem classification : Classification := by
  intro V _ _ M
  constructor
  · rintro ⟨hH, hF⟩
    have hne := hH.card_pos
    have hodd := healthy_odd hH
    obtain ⟨p, hp, hpos⟩ := id hH
    obtain ⟨v, hv⟩ := Finite.exists_min p
    obtain ⟨q, hq, hk⟩ := hF v
    have hr := card_rest hq
    have hle : Fintype.card V ≤ 7 := by
      rcases supp_card_cases hq hk with h | h
      · have := card_le hp hpos hv hq one_pos (hq.one_int h); omega
      · have := card_le hp hpos hv hq three_pos (hq.three_int h); omega
    have hge : 1 ≤ #(supp q) := by rcases supp_card_cases hq hk with h | h <;> omega
    have hcases : Fintype.card V = 3 ∨ Fintype.card V = 5 ∨ Fintype.card V = 7 := by
      rcases hodd with ⟨m, hm⟩; omega
    rcases hcases with h | h | h
    · exact Or.inl ⟨hH, Or.inl h⟩
    · exact Or.inl ⟨hH, Or.inr h⟩
    · obtain ⟨h1, h2⟩ := balanced_of_seven hp hpos hF h
      exact Or.inr (same_seven h h1 h2)
  · rintro (⟨hH, h⟩ | h)
    · exact ⟨hH, fragile_small h⟩
    · obtain ⟨h1, h2⟩ := seven_balanced h
      have : Nonempty V := ⟨h.choose.symm 0⟩
      exact (balancedExamples V M 1 h1 h2).2

end MetaBan
