import BanOrder.Statement

open Finset
namespace BanOrder
variable {V : Type} [Fintype V] [DecidableEq V]

/-- total advantage over the cutoff -/
noncomputable def Meta.str (M : Meta V) (θ : ℝ) (L : Finset V) (x : V) : ℝ :=
  ∑ y ∈ L.erase x, M.use y * (M.w x y - θ)

lemma str_eq (M : Meta V) (θ : ℝ) (L : Finset V) (x : V) :
    M.str θ L x = ∑ y ∈ L.erase x, M.use y * M.w x y - θ * ∑ y ∈ L.erase x, M.use y := by
  simp only [Meta.str, mul_sub, sum_sub_distrib, mul_sum]
  congr 1; exact sum_congr rfl fun _ _ => mul_comm _ _

lemma lt_winRate (M : Meta V) {θ : ℝ} (h : 0 ≤ θ) (L : Finset V) (x : V) :
    θ < M.winRate L x ↔ 0 < M.str θ L x := by
  rw [str_eq, Meta.winRate]
  rcases (L.erase x).eq_empty_or_nonempty with h0 | h0
  · simp [h0, h]
  · rw [lt_div_iff₀ (sum_pos (fun y _ => M.use_pos y) h0), sub_pos]

lemma tooStrong_iff (M : Meta V) {θ : ℝ} (h : 0 ≤ θ) (L : Finset V) (x : V) :
    M.TooStrong θ L x ↔ x ∈ L ∧ 0 < M.str θ L x := by
  rw [Meta.TooStrong, lt_winRate M h]

lemma str_insert (M : Meta V) (θ : ℝ) (L : Finset V) (x : V) :
    M.str θ (insert x L) x = M.str θ L x := by simp [Meta.str]

lemma final_iff (M : Meta V) {θ : ℝ} (h : 0 ≤ θ) (L : Finset V) :
    M.Final θ L ↔ (∀ x ∈ L, M.str θ L x ≤ 0) ∧ ∀ x ∉ L, 0 < M.str θ L x := by
  constructor
  · intro H
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · by_contra hc
      exact H _ (.inl ⟨x, (tooStrong_iff M h L x).2 ⟨hx, not_le.1 hc⟩, rfl⟩)
    · by_contra hc
      refine H _ (.inr ⟨x, hx, ?_, rfl⟩)
      rw [tooStrong_iff M h, str_insert]; exact fun hh => hc hh.2
  · rintro ⟨h1, h2⟩ L' (⟨x, hx, -⟩ | ⟨x, hx, hn, -⟩)
    · rw [tooStrong_iff M h] at hx; exact absurd hx.2 (not_lt.2 (h1 x hx.1))
    · rw [tooStrong_iff M h, str_insert] at hn; exact hn ⟨mem_insert_self _ _, h2 x hx⟩

/-- pair total, zero on the diagonal -/
noncomputable def Meta.e (M : Meta V) (θ : ℝ) (x y : V) : ℝ :=
  if y = x then 0 else M.w x y - θ

lemma str_e (M : Meta V) (θ : ℝ) (L : Finset V) (x : V) :
    M.str θ L x = ∑ y ∈ L, M.use y * M.e θ x y := by
  rw [Meta.str, ← filter_ne', sum_filter]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : y = x <;> simp [Meta.e, hy]

lemma e_add (M : Meta V) (θ : ℝ) (x y : V) :
    M.e θ x y + M.e θ y x = if y = x then 0 else 1 - 2 * θ := by
  unfold Meta.e
  by_cases hy : y = x
  · simp [hy]
  · rw [ite_eq_right hy, ite_eq_right (Ne.symm hy), ite_eq_right hy]; linarith [M.pair x y]

/-- `∑ₓ∈A ∑_y∈B`, both orders added -/
noncomputable def Meta.tot (M : Meta V) (θ : ℝ) (A B : Finset V) : ℝ :=
  ∑ x ∈ A, M.use x * ∑ y ∈ B, M.use y * M.e θ x y

lemma tot_add (M : Meta V) (θ : ℝ) (A B : Finset V) :
    M.tot θ A B + M.tot θ B A
      = (1 - 2 * θ) * ((∑ x ∈ A, M.use x) * (∑ x ∈ B, M.use x) - ∑ x ∈ A ∩ B, M.use x ^ 2) := by
  have h2 : M.tot θ B A = ∑ x ∈ A, ∑ y ∈ B, M.use x * (M.use y * M.e θ y x) := by
    unfold Meta.tot; simp_rw [mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have h1 : M.tot θ A B = ∑ x ∈ A, ∑ y ∈ B, M.use x * (M.use y * M.e θ x y) := by
    unfold Meta.tot; simp_rw [mul_sum]
  have h3 : ∑ x ∈ A ∩ B, M.use x ^ 2
      = ∑ x ∈ A, ∑ y ∈ B, if y = x then M.use x * M.use y else 0 := by
    simp only [sum_ite_eq', ← sum_filter, filter_mem_eq_inter]
    exact sum_congr rfl fun _ _ => by ring
  rw [h1, h2, h3, sum_mul_sum, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have := e_add M θ x y
  split_ifs at this ⊢ with hy
  · linear_combination M.use x * M.use y * this
  · linear_combination M.use x * M.use y * this

/-- The key inequality. `S` is final and no decision at `L` leads towards `S`. -/
lemma key (M : Meta V) {θ : ℝ} (h : 1 / 2 ≤ θ) {S L : Finset V} (hS : M.Final θ S) (hne : L ≠ S)
    (h1 : ∀ x ∈ L \ S, M.str θ L x ≤ 0) (h2 : ∀ x ∈ S \ L, 0 < M.str θ L x) :
    0 < (2 * θ - 1) * ((∑ x ∈ L \ S, M.use x - ∑ x ∈ S \ L, M.use x) ^ 2 -
      (∑ x ∈ L \ S, M.use x ^ 2 + ∑ x ∈ S \ L, M.use x ^ 2)) := by
  rw [final_iff M (by linarith)] at hS
  have split (x : V) : M.str θ L x - M.str θ S x
      = ∑ y ∈ L \ S, M.use y * M.e θ x y - ∑ y ∈ S \ L, M.use y * M.e θ x y := by
    rw [str_e, str_e, ← sum_sdiff_sub_sum_sdiff]
  have a1 : ∀ x ∈ L \ S,
      M.use x * ∑ y ∈ L \ S, M.use y * M.e θ x y < M.use x * ∑ y ∈ S \ L, M.use y * M.e θ x y := by
    intro x hx
    refine mul_lt_mul_of_pos_left ?_ (M.use_pos x)
    linarith [split x, h1 x hx, hS.2 x (mem_sdiff.1 hx).2]
  have a2 : ∀ x ∈ S \ L,
      M.use x * ∑ y ∈ S \ L, M.use y * M.e θ x y < M.use x * ∑ y ∈ L \ S, M.use y * M.e θ x y := by
    intro x hx
    refine mul_lt_mul_of_pos_left ?_ (M.use_pos x)
    linarith [split x, h2 x hx, hS.1 x (mem_sdiff.1 hx).1]
  have b1 : M.tot θ (L \ S) (L \ S) ≤ M.tot θ (L \ S) (S \ L) := sum_le_sum fun x hx => (a1 x hx).le
  have b2 : M.tot θ (S \ L) (S \ L) ≤ M.tot θ (S \ L) (L \ S) := sum_le_sum fun x hx => (a2 x hx).le
  have c : M.tot θ (L \ S) (L \ S) + M.tot θ (S \ L) (S \ L)
      < M.tot θ (L \ S) (S \ L) + M.tot θ (S \ L) (L \ S) := by
    rcases (L \ S).eq_empty_or_nonempty with h0 | h0
    · rcases (S \ L).eq_empty_or_nonempty with h0' | h0'
      · exact absurd (Subset.antisymm (sdiff_eq_empty_iff_subset.1 h0)
          (sdiff_eq_empty_iff_subset.1 h0')) hne
      · exact add_lt_add_of_le_of_lt b1 (sum_lt_sum_of_nonempty h0' a2)
    · exact add_lt_add_of_lt_of_le (sum_lt_sum_of_nonempty h0 a1) b2
  have t1 := tot_add M θ (L \ S) (L \ S)
  have t2 := tot_add M θ (S \ L) (S \ L)
  have t3 := tot_add M θ (L \ S) (S \ L)
  have hd : (L \ S) ∩ (S \ L) = ∅ := by
    ext x; simp only [mem_inter, mem_sdiff, notMem_empty]; tauto
  rw [hd, sum_empty] at t3
  rw [inter_self] at t1 t2
  linarith

theorem zeroTolerance : ZeroTolerance := by
  intro V _ _ M S hS
  have move : ∀ L, L ≠ S →
      ∃ L', M.Step (1 / 2) L L' ∧ #(symmDiff L' S) + 1 = #(symmDiff L S) := by
    intro L hL
    by_contra hc
    have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have := key M le_rfl hS hL ?_ ?_
    · norm_num at this
    · intro x hx
      by_contra h0
      have hx' := mem_sdiff.1 hx
      refine hc ⟨L.erase x, .inl ⟨x, (tooStrong_iff M hh L x).2 ⟨hx'.1, not_le.1 h0⟩, rfl⟩, ?_⟩
      have : symmDiff (L.erase x) S = (symmDiff L S).erase x := by
        ext y; simp only [mem_symmDiff, mem_erase]
        by_cases hy : y = x
        · subst hy; simp [hx'.2]
        · simp [hy]
      rw [this, card_erase_add_one]
      simp [mem_symmDiff, hx'.1, hx'.2]
    · intro x hx
      by_contra h0
      have hx' := mem_sdiff.1 hx
      refine hc ⟨insert x L, .inr ⟨x, hx'.2, ?_, rfl⟩, ?_⟩
      · rw [tooStrong_iff M hh, str_insert]; exact fun h => h0 h.2
      have : symmDiff (insert x L) S = (symmDiff L S).erase x := by
        ext y; simp only [mem_symmDiff, mem_erase, mem_insert]
        by_cases hy : y = x
        · subst hy; simp [hx'.1]
        · simp [hy]
      rw [this, card_erase_add_one]
      simp [mem_symmDiff, hx'.1, hx'.2]
  refine ⟨fun S' hS' => ?_, move⟩
  by_contra hne
  obtain ⟨L', hL', -⟩ := move S' hne
  exact hS' L' hL'

theorem gap : Gap := by
  intro V _ _ M θ S S' h hS hS' hne
  have h0 : (0 : ℝ) ≤ θ := by linarith
  have hf := (final_iff M h0 S).1 hS
  have hf' := (final_iff M h0 S').1 hS'
  have k := key M h hS' hne (fun x hx => hf.1 x (mem_sdiff.1 hx).1)
    (fun x hx => hf.2 x (mem_sdiff.1 hx).2)
  have k' : ∑ x ∈ S \ S', M.use x ^ 2 + ∑ x ∈ S' \ S, M.use x ^ 2 <
      (∑ x ∈ S \ S', M.use x - ∑ x ∈ S' \ S, M.use x) ^ 2 := by
    by_contra hc
    exact absurd k (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)))
  refine ⟨?_, k', fun hu => ?_⟩
  · by_contra hd
    have hd := disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hd)
    have ne1 : S.Nonempty := by
      by_contra he
      have he := not_nonempty_iff_eq_empty.1 he
      obtain ⟨x, hx⟩ : S'.Nonempty := by
        rw [nonempty_iff_ne_empty]; rintro rfl; exact hne he
      have := hf.2 x (by simp [he]); simp [str_e, he] at this
    have ne2 : S'.Nonempty := by
      by_contra he
      have he := not_nonempty_iff_eq_empty.1 he
      obtain ⟨x, hx⟩ := ne1
      have := hf'.2 x (by simp [he]); simp [str_e, he] at this
    have p1 : 0 < M.tot θ S S' := sum_pos (fun x hx =>
      mul_pos (M.use_pos x) (by rw [← str_e]; exact hf'.2 x (disjoint_left.1 hd hx))) ne1
    have p2 : 0 < M.tot θ S' S := sum_pos (fun x hx =>
      mul_pos (M.use_pos x) (by rw [← str_e]; exact hf.2 x (disjoint_right.1 hd hx))) ne2
    have t := tot_add M θ S S'
    rw [disjoint_iff_inter_eq_empty.1 hd, sum_empty, sub_zero] at t
    have q1 := sum_pos (fun x (_ : x ∈ S) => M.use_pos x) ne1
    have q2 := sum_pos (fun x (_ : x ∈ S') => M.use_pos x) ne2
    nlinarith [mul_pos q1 q2, mul_nonneg (by linarith : (0:ℝ) ≤ 2 * θ - 1) (mul_pos q1 q2).le]
  · simp only [hu, one_pow, sum_const, nsmul_eq_mul, mul_one] at k'
    exact_mod_cast k'

theorem endlessLoop : EndlessLoop := by
  intro θ h h1
  let w : Fin 3 → Fin 3 → ℝ := ![![1/2, 1, θ], ![0, 1/2, 1], ![1 - θ, 0, 1/2]]
  refine ⟨⟨w, fun _ => 1, ?_, ?_, fun _ => one_pos⟩, fun _ => rfl, ?_⟩
  · intro x y; fin_cases x <;> fin_cases y <;> simp [w] <;> linarith
  · intro x y; fin_cases x <;> fin_cases y <;> simp [w] <;> norm_num
  · intro L hL
    rw [final_iff _ (by linarith)] at hL
    obtain ⟨a, b⟩ := hL
    simp only [str_e, Meta.e] at a b
    have a0 := a 0; have a1 := a 1; have a2 := a 2
    have b0 := b 0; have b1 := b 1; have b2 := b 2
    clear a b
    rw [← filter_univ_mem L] at a0 a1 a2 b0 b1 b2
    simp only [sum_filter, Fin.sum_univ_three, mem_filter, mem_univ, true_and] at a0 a1 a2 b0 b1 b2
    by_cases h0 : (0 : Fin 3) ∈ L <;> by_cases h1' : (1 : Fin 3) ∈ L <;>
      by_cases h2 : (2 : Fin 3) ∈ L <;>
      simp [h0, h1', h2, w] at a0 a1 a2 b0 b1 b2 <;> linarith

end BanOrder
