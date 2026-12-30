import MetaBan.Statement

open Finset

set_option linter.unusedSectionVars false

namespace MetaBan
variable {V : Type} [Fintype V] [DecidableEq V] (M : Meta V)

namespace Meta

theorem score_self (a : V) : M.score a a = 0 := by simp [score]

theorem score_skew (a b : V) : M.score b a = - M.score a b := by simp [score]

theorem score_cases {a b : V} (h : a ≠ b) : M.score a b = 1 ∨ M.score a b = -1 := by
  have := M.clear a b h
  cases hb : M.beats b a <;> simp [score, this, hb]

theorem score_eq_one {a b : V} : M.score a b = 1 ↔ M.beats a b = true := by
  by_cases h : a = b
  · subst h; simp [score, M.irrefl]
  · have := M.clear a b h
    cases hb : M.beats b a <;> simp [score, this, hb]

theorem score_le (a b : V) : |M.score a b| ≤ 1 := by
  by_cases h : a = b
  · subst h; simp [score]
  · rcases M.score_cases h with h | h <;> simp [h]

/-- Payoff of the mixed strategy `p` against `b`. -/
noncomputable def pay (p : V → ℝ) (b : V) : ℝ := ∑ a, p a * (M.score a b : ℝ)

theorem pay_skew (p q : V → ℝ) : ∑ b, q b * M.pay p b = - ∑ a, p a * M.pay q a := by
  simp only [pay, mul_sum]
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [M.score_skew a b]; push_cast; ring

/-- The matrix of a metagame with an even number of teams is invertible. -/
theorem det_ne_zero (U : Finset V) (hU : Even #U) :
    (Matrix.of fun a b : U => M.score a b).det ≠ 0 := by
  intro h
  set B : Matrix U U ℤ := Matrix.of fun a b : U => M.score a b with hB
  have h2 : (B.map (Int.castRingHom (ZMod 2))).det = 0 := by
    have := (RingHom.map_det (Int.castRingHom (ZMod 2)) B).symm
    rw [h, map_zero] at this
    exact this
  have hent : ∀ a b : U, (B.map (Int.castRingHom (ZMod 2))) a b = if a = b then 0 else 1 := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp [hB, score_self]
    · have : (a : V) ≠ b := fun h => hab (Subtype.ext h)
      rcases M.score_cases this with h | h <;> simp [hB, h, hab]
  have hsq : B.map (Int.castRingHom (ZMod 2)) * B.map (Int.castRingHom (ZMod 2)) = 1 := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [hent]
    have h1 : ∀ c : U, ((if a = c then (0 : ZMod 2) else 1) * if c = b then 0 else 1)
        = 1 - (if a = c then 1 else 0) - (if c = b then 1 else 0)
          + (if a = c then (if c = b then 1 else 0) else 0) := by
      intro c; split_ifs <;> ring
    simp only [h1, sum_add_distrib, sum_sub_distrib, sum_ite_eq, sum_ite_eq', mem_univ, ite_true]
    have hc : ((Fintype.card U : ℕ) : ZMod 2) = 0 := by
      rw [Fintype.card_coe]; exact (ZMod.natCast_eq_zero_iff_even).2 hU
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp only [sum_const, card_univ, nsmul_eq_mul, hc, Matrix.one_apply]
    split_ifs <;> linear_combination -h11
  have := congrArg Matrix.det hsq
  rw [Matrix.det_mul, h2] at this
  simp at this

/-- On an even number of teams, only the zero vector has payoff zero everywhere. -/
theorem eq_zero_of_even (U : Finset V) (hU : Even #U) (x : V → ℝ) (hx : ∀ a, a ∉ U → x a = 0)
    (h : ∀ b ∈ U, M.pay x b = 0) : ∀ a, x a = 0 := by
  have hd := M.det_ne_zero U hU
  set B : Matrix U U ℤ := Matrix.of fun a b : U => M.score a b with hB
  have hd' : (B.map (Int.castRingHom ℝ)).det ≠ 0 := by
    have := (RingHom.map_det (Int.castRingHom ℝ) B).symm
    intro h0
    apply hd
    have h3 : (Int.castRingHom ℝ) B.det = 0 := by rw [← this]; exact h0
    simpa using h3
  have hv : Matrix.vecMul (fun a : U => x a) (B.map (Int.castRingHom ℝ)) = 0 := by
    ext b
    have := h b b.2
    rw [pay, ← sum_subset (subset_univ U) (by intro a _ ha; rw [hx a ha, zero_mul])] at this
    rw [← sum_coe_sort] at this
    simpa [Matrix.vecMul, dotProduct, hB] using this
  have := Matrix.eq_zero_of_vecMul_eq_zero hd' hv
  intro a
  by_cases ha : a ∈ U
  · exact congrFun this ⟨a, ha⟩
  · exact hx a ha

variable {M}

theorem IsOptimal.pay_nonneg {A : Finset V} {p : V → ℝ} (h : M.IsOptimal A p) {b : V}
    (hb : b ∈ A) : 0 ≤ M.pay p b := h.safe b hb

/-- An optimal strategy scores exactly zero against every team used by an optimal strategy. -/
theorem IsOptimal.pay_eq_zero {A : Finset V} {p q : V → ℝ} (hp : M.IsOptimal A p)
    (hq : M.IsOptimal A q) {b : V} (hb : q b ≠ 0) : M.pay p b = 0 := by
  have nn : ∀ {p q : V → ℝ}, M.IsOptimal A p → M.IsOptimal A q → ∀ b, 0 ≤ q b * M.pay p b := by
    intro p q hp hq b
    by_cases hbA : b ∈ A
    · exact mul_nonneg (hq.nonneg b) (hp.pay_nonneg hbA)
    · rw [hq.allowed b hbA, zero_mul]
  have h0 : ∑ b, q b * M.pay p b = 0 := by
    apply le_antisymm
    · rw [M.pay_skew]; exact neg_nonpos.2 (sum_nonneg fun a _ => nn hq hp a)
    · exact sum_nonneg fun a _ => nn hp hq a
  have := (sum_eq_zero_iff_of_nonneg fun b _ => nn hp hq b).1 h0 b (mem_univ b)
  exact (mul_eq_zero.1 this).resolve_left hb

theorem IsOptimal.exists_ne {A : Finset V} {p : V → ℝ} (hp : M.IsOptimal A p) :
    ∃ a, p a ≠ 0 := by
  by_contra h
  push Not at h
  have := hp.total
  simp [h] at this

theorem IsOptimal.odd {A : Finset V} {p : V → ℝ} (hp : M.IsOptimal A p) :
    Odd #{a | p a ≠ 0} := by
  rw [← Nat.not_even_iff_odd]
  intro he
  obtain ⟨a, ha⟩ := hp.exists_ne
  exact ha (M.eq_zero_of_even _ he p (by simp) (by
    intro b hb; exact hp.pay_eq_zero hp (by simpa using hb)) a)

theorem IsOptimal.unique {A : Finset V} {p q : V → ℝ} (hp : M.IsOptimal A p)
    (hq : M.IsOptimal A q) : p = q := by
  set U : Finset V := {a | p a ≠ 0 ∨ q a ≠ 0} with hU
  have hmem : ∀ a, a ∉ U → p a = 0 ∧ q a = 0 := by intro a ha; simpa [hU, not_or] using ha
  have hpU : ∀ b ∈ U, M.pay p b = 0 := by
    intro b hb
    rcases (by simpa [hU] using hb : p b ≠ 0 ∨ q b ≠ 0) with h | h
    · exact hp.pay_eq_zero hp h
    · exact hp.pay_eq_zero hq h
  have hqU : ∀ b ∈ U, M.pay q b = 0 := by
    intro b hb
    rcases (by simpa [hU] using hb : p b ≠ 0 ∨ q b ≠ 0) with h | h
    · exact hq.pay_eq_zero hp h
    · exact hq.pay_eq_zero hq h
  obtain ⟨u, hu⟩ := hp.exists_ne
  have huU : u ∈ U := by simp [hU, hu]
  rcases Nat.even_or_odd #U with he | ho
  · exact absurd (M.eq_zero_of_even U he p (fun a ha => (hmem a ha).1) hpU u) hu
  · have key := M.eq_zero_of_even (U.erase u) (by
        rw [card_erase_of_mem huU]; exact Nat.Odd.sub_odd ho odd_one)
      (fun a => p a * q u - q a * p u) (by
        intro a ha
        by_cases hau : a = u
        · subst hau; ring
        · have := hmem a (fun h => ha (mem_erase.2 ⟨hau, h⟩))
          simp [this.1, this.2]) (by
        intro b hb
        have hb' := (mem_erase.1 hb).2
        have : M.pay (fun a => p a * q u - q a * p u) b = q u * M.pay p b - p u * M.pay q b := by
          simp only [pay, mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun a _ => by ring
        rw [this, hpU b hb', hqU b hb']; ring)
    have hs : ∑ a, (p a * q u - q a * p u) = 0 := sum_eq_zero fun a _ => key a
    rw [sum_sub_distrib, ← sum_mul, ← sum_mul, hp.total, hq.total] at hs
    ext a
    have := key a
    have h1 : q u = p u := by linarith
    rw [h1] at this
    have h2 : (p a - q a) * p u = 0 := by linarith
    linarith [(mul_eq_zero.1 h2).resolve_right hu]

/-- Outside its support, the optimal strategy strictly wins. -/
theorem IsOptimal.pay_ne_zero {A : Finset V} {p : V → ℝ} (hp : M.IsOptimal A p) {w : V}
    (hw : p w = 0) : M.pay p w ≠ 0 := by
  intro h0
  obtain ⟨a, ha⟩ := hp.exists_ne
  refine ha (M.eq_zero_of_even (insert w (univ.filter fun a => p a ≠ 0)) ?_ p ?_ ?_ a)
  · rw [card_insert_of_notMem (by simp [hw])]; exact hp.odd.add_one
  · intro a ha; simp only [mem_insert, mem_filter, mem_univ, true_and, not_or, not_not] at ha
    exact ha.2
  · intro b hb
    rcases mem_insert.1 hb with rfl | hb
    · exact h0
    · exact hp.pay_eq_zero hp (by simpa using hb)

variable (M)

/-- An optimal strategy exists: the symmetric case of von Neumann's minimax theorem. -/
theorem exists_optimal (A : Finset V) (hA : A.Nonempty) : ∃ p, M.IsOptimal A p := by
  let K : Set (V → ℝ) := stdSimplex ℝ V ∩ {p | ∀ a, a ∉ A → p a = 0}
  let L : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun p b => if b ∈ A then M.pay p b else 0
      map_add' := by
        intro x y; ext b; by_cases hb : b ∈ A <;> simp [hb, pay, add_mul, sum_add_distrib]
      map_smul' := by
        intro c x; ext b; by_cases hb : b ∈ A <;> simp [hb, pay, mul_assoc, mul_sum] }
  have hKcl : IsClosed {p : V → ℝ | ∀ a, a ∉ A → p a = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply a) continuous_const
  have hKc : IsCompact K := (isCompact_stdSimplex ℝ V).inter_right hKcl
  have hKconv : Convex ℝ K := by
    refine (convex_stdSimplex ℝ V).inter ?_
    intro x hx y hy a b _ _ _ c hc
    simp [hx c hc, hy c hc]
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  by_contra hno
  push Not at hno
  have hdisj : Disjoint (L '' K) (Set.Ici (0 : V → ℝ)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ h0
    refine hno p ⟨hp.1.1, hp.2, hp.1.2, fun b hb => ?_⟩
    have := h0 b
    simpa [L, hb, pay] using this
  obtain ⟨f, u, w, h1, huw, h2⟩ := geometric_hahn_banach_compact_closed
    (hKconv.linear_image L) (hKc.image hLc) (convex_Ici 0) isClosed_Ici hdisj
  have hw0 : w < 0 := by simpa using h2 0 (by simp)
  set c : V → ℝ := fun b => f (Pi.single b 1) with hc
  have hf : ∀ y, f y = ∑ b, y b * c b := by
    intro y
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum]
    refine sum_congr rfl fun b _ => ?_
    have : (Pi.single b (y b) : V → ℝ) = y b • Pi.single b 1 := by
      ext a; by_cases h : a = b
      · subst h; simp
      · simp [h]
    rw [this, map_smul, smul_eq_mul]
  have hcn : ∀ b, 0 ≤ c b := by
    intro b
    by_contra hneg
    push Not at hneg
    have := h2 ((w / c b) • Pi.single b 1) (by
      intro a
      have : 0 ≤ w / c b := (div_pos_of_neg_of_neg hw0 hneg).le
      by_cases h : a = b
      · subst h; simpa using this
      · simp [h])
    rw [map_smul, smul_eq_mul] at this
    change w < w / c b * c b at this
    rw [div_mul_cancel₀ _ hneg.ne] at this
    exact lt_irrefl _ this
  have hneg : ∀ p ∈ K, ∑ b ∈ A, M.pay p b * c b < 0 := by
    intro p hp
    have := h1 (L p) ⟨p, hp, rfl⟩
    rw [hf, ← sum_subset (subset_univ A) (by intro b _ hb; simp [L, hb])] at this
    have h3 : ∑ b ∈ A, (L p) b * c b = ∑ b ∈ A, M.pay p b * c b :=
      sum_congr rfl fun b hb => by simp [L, hb]
    linarith
  set d : V → ℝ := fun a => if a ∈ A then c a else 0 with hd
  have hdn : ∀ a, 0 ≤ d a := by intro a; simp only [hd]; split_ifs; exacts [hcn a, le_rfl]
  have hself : ∑ b, d b * M.pay d b = 0 := by have := M.pay_skew d d; linarith
  rcases (sum_nonneg fun a (_ : a ∈ univ) => hdn a).eq_or_lt with hs | hs
  · obtain ⟨a, ha⟩ := hA
    have hz := (sum_eq_zero_iff_of_nonneg fun a _ => hdn a).1 hs.symm
    have hza : ∀ b ∈ A, c b = 0 := by intro b hb; simpa [hd, hb] using hz b (mem_univ b)
    have := hneg (Pi.single a 1) ⟨single_mem_stdSimplex ℝ a, by
      intro b hb; exact Pi.single_eq_of_ne (by rintro rfl; exact hb ha) _⟩
    rw [sum_eq_zero fun b hb => by rw [hza b hb, mul_zero]] at this
    exact lt_irrefl _ this
  · set S := ∑ a, d a with hS
    have := hneg (fun a => d a / S) ⟨⟨fun a => div_nonneg (hdn a) hs.le, by
        rw [← sum_div]; exact div_self hs.ne'⟩, by intro a ha; simp [hd, ha]⟩
    have h4 : ∑ b ∈ A, M.pay (fun a => d a / S) b * c b = (∑ b, d b * M.pay d b) / S := by
      rw [sum_div, ← sum_subset (subset_univ A) (by intro b _ hb; simp [hd, hb])]
      refine sum_congr rfl fun b hb => ?_
      have : M.pay (fun a => d a / S) b = M.pay d b / S := by
        simp only [pay, sum_div]; exact sum_congr rfl fun a _ => by ring
      rw [this]
      have : d b = c b := by simp [hd, hb]
      rw [this]; ring
    rw [h4, hself, zero_div] at this
    exact lt_irrefl _ this

end Meta
end MetaBan
