import BanOrder.Tools

open Finset
namespace BanOrder

lemma exists_p {θ : ℝ} (h : 1 / 2 < θ) (h1 : θ < 1) {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hg : (a : ℝ) + b < ((a : ℝ) - b) ^ 2) :
    ∃ p : ℝ, 0 ≤ θ + p ∧ θ + p ≤ 1 ∧ 0 < ((a : ℝ) - 1) * ((2 * θ - 1) / 2) + b * p ∧
      0 < ((b : ℝ) - 1) * ((2 * θ - 1) / 2) - a * ((2 * θ - 1) + p) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  have hb0 : (0 : ℝ) < b := by linarith
  have ha0 : (0 : ℝ) < a := by linarith
  set d := 2 * θ - 1 with hd
  have hd0 : 0 < d := by linarith
  have hlo : -(((a : ℝ) - 1) * (d / 2)) / b < (((b : ℝ) - 1) * (d / 2) - a * d) / a := by
    rw [div_lt_div_iff₀ hb0 ha0]
    nlinarith [mul_lt_mul_of_pos_left hg hd0]
  have hlo' : -(d / 2) ≤ -(((a : ℝ) - 1) * (d / 2)) / b := by
    rw [le_div_iff₀ hb0]; nlinarith
  have hlo'' : -(((a : ℝ) - 1) * (d / 2)) / b ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ hb0.le
    have := mul_nonneg (by linarith : (0:ℝ) ≤ (a:ℝ) - 1) (by linarith : (0:ℝ) ≤ d / 2)
    linarith
  obtain ⟨p, hp1, hp2⟩ := exists_between (lt_min hlo
    (by linarith : -(((a : ℝ) - 1) * (d / 2)) / b < 1 - θ))
  have hp3 := lt_of_lt_of_le hp2 (min_le_left _ _)
  have hp4 := lt_of_lt_of_le hp2 (min_le_right _ _)
  have hp5 : -(d / 2) < p := lt_of_le_of_lt hlo' hp1
  rw [div_lt_iff₀ hb0] at hp1
  rw [lt_div_iff₀ ha0] at hp3
  exact ⟨p, by linarith, by linarith, by linarith, by linarith⟩

set_option maxHeartbeats 2000000 in
lemma sharp_aux {θ : ℝ} (h : 1 / 2 < θ) (h1 : θ < 1) {a b : ℕ} (hab : a < b)
    (hg : (a : ℝ) + b < ((a : ℝ) - b) ^ 2) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (M : Meta V) (S S' : Finset V),
      (∀ x, M.use x = 1) ∧ M.Final θ S ∧ M.Final θ S' ∧ #(S \ S') = a ∧ #(S' \ S) = b := by
  have hb2 : 2 ≤ b := by
    by_contra hc
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 1 := by omega
    norm_num at hg
  have hb2' : (2 : ℝ) ≤ b := by exact_mod_cast hb2
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  obtain ⟨p, p0, p1, p2, p3⟩ : ∃ p : ℝ, 0 ≤ θ + p ∧ θ + p ≤ 1 ∧
      (1 ≤ a → 0 < ((a : ℝ) - 1) * ((2 * θ - 1) / 2) + b * p) ∧
      0 < ((b : ℝ) - 1) * ((2 * θ - 1) / 2) - a * ((2 * θ - 1) + p) := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · refine ⟨0, by linarith, by linarith, by omega, ?_⟩
      subst h0; push_cast; nlinarith
    · obtain ⟨p, q0, q1, q2, q3⟩ := exists_p h h1 h0 hab hg
      exact ⟨p, q0, q1, fun _ => q2, q3⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (((b : ℝ) + 1) / (1 - θ))
  have hN1 : (b : ℝ) + 1 < N * (1 - θ) := (div_lt_iff₀ (by linarith)).1 hN
  have hN0 : (0 : ℝ) < N := by
    by_contra hc; nlinarith
  have hN2 : (1 : ℝ) ≤ N := by exact_mod_cast (by exact_mod_cast hN0 : 0 < N)
  set d := 2 * θ - 1 with hd
  have hd0 : 0 < d := by linarith
  set xa := ((a : ℝ) - 1) * (d / 2) / N with hxa
  set xb := ((b : ℝ) - 1) * (d / 2) / N with hxb
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have xa1 : N * xa = ((a : ℝ) - 1) * (d / 2) := by rw [hxa]; field_simp
  have xb1 : N * xb = ((b : ℝ) - 1) * (d / 2) := by rw [hxb]; field_simp
  have xa2 : -(d / 2) ≤ xa := by rw [hxa, le_div_iff₀ hN0]; nlinarith
  have xb0 : 0 ≤ xb := by rw [hxb]; apply div_nonneg _ hN0.le; nlinarith
  have xb2 : xb ≤ 1 - θ := by rw [hxb, div_le_iff₀ hN0]; nlinarith
  have xa3 : xa ≤ 1 - θ := by rw [hxa, div_le_iff₀ hN0]; nlinarith
  let m : Fin N ⊕ Fin a ⊕ Fin b → Fin N ⊕ Fin a ⊕ Fin b → ℝ
    | .inl _, .inl _ => -(d / 2)
    | .inl _, .inr (.inl _) => -d - xa
    | .inl _, .inr (.inr _) => -d - xb
    | .inr (.inl _), .inl _ => xa
    | .inr (.inr _), .inl _ => xb
    | .inr (.inl _), .inr (.inl _) => -(d / 2)
    | .inr (.inl _), .inr (.inr _) => p
    | .inr (.inr _), .inr (.inl _) => -d - p
    | .inr (.inr _), .inr (.inr _) => -(d / 2)
  have m0 : ∀ x y, 0 ≤ θ + m x y := by
    rintro (x | x | x) (y | y | y) <;> simp only [m] <;> linarith
  have m1 : ∀ x y, m x y + m y x = 1 - 2 * θ := by
    rintro (x | x | x) (y | y | y) <;> simp only [m] <;> linarith
  let S : Finset (Fin N ⊕ Fin a ⊕ Fin b) := univ.filter fun x => ∀ j, x ≠ .inr (.inr j)
  let S' : Finset (Fin N ⊕ Fin a ⊕ Fin b) := univ.filter fun x => ∀ j, x ≠ .inr (.inl j)
  refine ⟨_, inferInstance, inferInstance, ofAdv θ m m0 m1, S, S', fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · rw [final_iff _ (by linarith)]
    simp only [str_adv]
    constructor
    · rintro (x | x | x) hx
      · refine sum_nonpos fun y _ => ?_
        rcases y with y | y | y <;> simp only [m] <;> split_ifs <;> linarith
      · simp only [S, Fintype.sum_sum_type, m, mem_filter, mem_univ, true_and]
        simp [sum_other]; linarith
      · simp [S] at hx
    · rintro (x | x | x) hx
      · simp [S] at hx
      · simp [S] at hx
      · simp only [S, Fintype.sum_sum_type, m, mem_filter, mem_univ, true_and]
        simp; linarith
  · rw [final_iff _ (by linarith)]
    simp only [str_adv]
    constructor
    · rintro (x | x | x) hx
      · refine sum_nonpos fun y _ => ?_
        rcases y with y | y | y <;> simp only [m] <;> split_ifs <;> linarith
      · simp [S'] at hx
      · simp only [S', Fintype.sum_sum_type, m, mem_filter, mem_univ, true_and]
        simp [sum_other]; linarith
    · rintro (x | x | x) hx
      · simp [S'] at hx
      · simp only [S', Fintype.sum_sum_type, m, mem_filter, mem_univ, true_and]
        have := p2 (by have := x.2; omega)
        simp; linarith
      · simp [S'] at hx
  · have : S \ S' = univ.map ((Function.Embedding.inl).trans .inr) := by
      ext (x | x | x) <;> simp [S, S']
    rw [this, card_map, card_univ, Fintype.card_fin]
  · have : S' \ S = univ.map ((Function.Embedding.inr).trans .inr) := by
      ext (x | x | x) <;> simp [S, S']
    rw [this, card_map, card_univ, Fintype.card_fin]

theorem gapSharp : GapSharp := by
  intro θ h h1 a b hg
  have hg' : (a : ℝ) + b < ((a : ℝ) - b) ^ 2 := by exact_mod_cast hg
  rcases lt_trichotomy a b with hab | hab | hab
  · exact sharp_aux h h1 hab hg'
  · subst hab; simp at hg; omega
  · obtain ⟨V, i1, i2, M, S, S', u, f, f', c, c'⟩ :=
      sharp_aux (a := b) (b := a) h h1 hab (by linarith [sub_sq_comm (a : ℝ) b])
    exact ⟨V, i1, i2, M, S', S, u, f', f, c', c⟩

end BanOrder
