import BanOrder.Strength

open Finset
namespace BanOrder

variable {θ d ε t : ℝ} {n N : ℕ}

lemma ban_of (P : Par θ n N d ε t) (L L' : Finset (Q N n)) (x : Q N n) (hx : x ∈ L)
    (h0 : 0 < (mg P).str θ L x) (hy : ∀ y ∈ L, (mg P).str θ L y ≤ (mg P).str θ L x)
    (hL : L' = L.erase x) : (mg P).BanStrongest θ L L' :=
  ⟨x, (tooStrong_iff (mg P) (by linarith [P.h]) L x).2 ⟨hx, h0⟩,
    fun y hyL => winRate_le (mg P) (fun _ => rfl) θ hx hyL (hy y hyL), hL⟩

lemma first (P : Par θ n N d ε t) :
    (mg P).BanStrongest θ (qf N n 0 True True True) (qf N n 0 False True True) := by
  have := P.ε0; have := P.t1; have ⟨_, _, _, _, _⟩ := P.basic
  have ha' : (mg P).str θ (qf N n 0 True True True) (.inr (.inr (.inl ()))) = ε * 2 := by
    rw [sA P 0 True True True (by omega)]
    simp only [ite_true, Nat.cast_zero, xa, cz]; ring
  refine ban_of P _ _ (.inr (.inr (.inl ()))) (by simp [qf]) (by rw [ha']; positivity) ?_ ?_
  · rintro (x | x | x | x | x) _ <;> rw [ha']
    · exact (sI P _ _).trans (by positivity)
    · rw [sB P 0 _ _ _ x (by omega)]
      simp only [ite_true, Nat.cast_zero, xb]; linarith
    · rw [sZ P 0 _ _ _ (by omega)]
      simp only [ite_true, Nat.cast_zero, xz]; linarith
    · rw [sC P 0 _ _ _ (by omega)]
      simp only [ite_true, Nat.cast_zero, xc]; linarith
  · ext (x | x | x | x | x) <;> simp [qf]

lemma second (P : Par θ n N d ε t) {k : ℕ} (hk : k + 1 ≤ n) :
    (mg P).BanStrongest θ (qf N n k False True True) (qf N n (k + 1) False True True) := by
  have := P.ε0; have := P.t1; have := P.t2; have ⟨_, _, _, _, _⟩ := P.basic
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have k1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have kd : 0 ≤ k * d := mul_nonneg k0 (by linarith)
  have ke : 0 ≤ k * ε := mul_nonneg k0 (by linarith)
  have ke' : (k : ℝ) * ε + ε ≤ n * ε := by nlinarith
  have kt : (k : ℝ) * (ε * t - 5 / 2 * ε) ≤ n * (ε * t - 5 / 2 * ε) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have val : ∀ j : Fin n, k ≤ j → (mg P).str θ (qf N n k False True True) (.inr (.inl j))
      = d + ε * (5 / 2) + k * (d + ε) := by
    intro j hj
    rw [sB P k _ _ _ j hj]
    simp only [ite_true, ite_false, xb]; ring
  refine ban_of P _ _ (.inr (.inl ⟨k, by omega⟩)) (by simp [qf]) ?_ ?_ ?_
  · rw [val ⟨k, by omega⟩ le_rfl]; linarith
  · rintro (x | x | x | x | x) hx <;> rw [val ⟨k, by omega⟩ le_rfl]
    · exact (sI P _ _).trans (by linarith)
    · rw [val x (by simpa [qf] using hx)]
    · simp [qf] at hx
    · rw [sZ P k _ _ _ (by omega)]
      simp only [ite_true, ite_false, xz, cz]; linarith
    · rw [sC P k _ _ _ (by omega)]
      simp only [ite_true, ite_false, xc]; linarith
  · ext (x | x | x | x | x)
    · simp [qf]
    · simp only [qf, mem_filter, mem_univ, true_and, mem_erase, ne_eq, Sum.inr.injEq,
        Sum.inl.injEq, Fin.ext_iff]; omega
    all_goals simp [qf]

lemma third (P : Par θ n N d ε t) :
    (mg P).BanStrongest θ (qf N n n False True True) (qf N n n False False True) := by
  have := P.ε0; have := P.t1; have ⟨_, _, _, _, _⟩ := P.basic
  have hz' : (mg P).str θ (qf N n n False True True) (.inr (.inr (.inr (.inl ()))))
      = d + n * d + (ε * n + ε * (11 / 4)) := by
    rw [sZ P n False True True le_rfl]
    simp only [ite_true, ite_false, xz, cz]; linarith
  refine ban_of P _ _ (.inr (.inr (.inr (.inl ())))) (by simp [qf]) (by rw [hz']; linarith) ?_ ?_
  · rintro (x | x | x | x | x) hx <;> rw [hz']
    · exact (sI P _ _).trans (by linarith)
    · exfalso; have := x.2; simp [qf] at hx; omega
    · simp [qf] at hx
    · rw [sC P n _ _ _ le_rfl]
      simp only [ite_true, ite_false, xc]; linarith
  · ext (x | x | x | x | x) <;> simp [qf]

lemma pos (P : Par θ n N d ε t) :
    0 < xa ε ∧ 0 < xz n d ε t ∧ 0 < xc n d ε ∧ ∀ j : Fin n, 0 < xb n d ε t j := by
  have N0 := P.hN0
  refine ⟨?_, ?_, ?_, fun j => ?_⟩
  · rw [← P.a.2.2]; exact mul_pos N0 P.a.1
  · rw [← P.z.2.2]; exact mul_pos N0 P.z.1
  · rw [← P.c.2.2]; exact mul_pos N0 P.c.1
  · rw [← (P.b j).2.2]; exact mul_pos N0 (P.b j).1

lemma fourth (P : Par θ n N d ε t) :
    (mg P).BanStrongest θ (qf N n n False False True) (qf N n n False False False) := by
  have hc : (mg P).str θ (qf N n n False False True) (.inr (.inr (.inr (.inr ()))))
      = xc n d ε := by
    rw [sC P n False False True le_rfl]; simp
  have h0 := (pos P).2.2.1
  refine ban_of P _ _ (.inr (.inr (.inr (.inr ())))) (by simp [qf]) (by rw [hc]; exact h0) ?_ ?_
  · rintro (x | x | x | x | x) hx <;> rw [hc]
    · exact (sI P _ _).trans h0.le
    · exfalso; have := x.2; simp [qf] at hx; omega
    · simp [qf] at hx
    · simp [qf] at hx
  · ext (x | x | x | x | x) <;> simp [qf]

theorem strongestFirst : StrongestFirst := by
  intro θ h h1 n₀
  obtain ⟨n, hn, hn2⟩ : ∃ n : ℕ, n₀ ≤ n ∧ 1 ≤ n := ⟨n₀ + 1, by omega, by omega⟩
  obtain ⟨N, ε, t, P⟩ := exists_par h h1 (by exact_mod_cast hn2 : (1 : ℝ) ≤ n)
  have := P.ε0; have := P.t1; have ⟨_, _, _, _, _⟩ := P.basic
  have hθ : 0 ≤ θ := by linarith
  have huniv : (univ : Finset (Q N n)) = qf N n 0 True True True := by
    ext (x | x | x | x | x) <;> simp [qf]
  have hgood : (univ : Finset (Q N n)).erase (.inr (.inr (.inr (.inr ()))))
      = qf N n 0 True True False := by
    ext (x | x | x | x | x) <;> simp [qf]
  have hpath : ∀ k, k ≤ n → Relation.ReflTransGen ((mg P).BanStrongest θ)
      (qf N n 0 False True True) (qf N n k False True True) := by
    intro k
    induction k with
    | zero => intro _; exact .refl
    | succ k ih => intro hk; exact (ih (by omega)).tail (second P hk)
  refine ⟨Q N n, inferInstance, inferInstance, mg P, .inr (.inr (.inr (.inr ()))),
    qf N n n False False False, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [huniv, tooStrong_iff (mg P) hθ, sC P 0 _ _ _ (by omega)]
    refine ⟨by simp [qf], ?_⟩
    simp only [ite_true, Nat.cast_zero, xc]; linarith
  · rw [hgood, final_iff (mg P) hθ]
    constructor
    · rintro (x | x | x | x | x) hx
      · exact sI P _ _
      · rw [sB P 0 _ _ _ x (by omega)]
        simp only [ite_true, ite_false, Nat.cast_zero, xb]; linarith
      · rw [sA P 0 _ _ _ (by omega)]
        simp only [ite_true, ite_false, Nat.cast_zero, xa, cz]; linarith
      · rw [sZ P 0 _ _ _ (by omega)]
        simp only [ite_true, ite_false, Nat.cast_zero, xz]; linarith
      · simp [qf] at hx
    · rintro (x | x | x | x | x) hx
      · simp [qf] at hx
      · simp [qf] at hx
      · simp [qf] at hx
      · simp [qf] at hx
      · rw [sC P 0 _ _ _ (by omega)]
        simp only [ite_true, Nat.cast_zero, xc]; linarith
  · rw [huniv]
    exact (((Relation.ReflTransGen.single (first P)).trans (hpath n le_rfl)).tail (third P)).tail (fourth P)
  · rw [final_iff (mg P) hθ]
    constructor
    · rintro (x | x | x | x | x) hx
      · exact sI P _ _
      · exfalso; have := x.2; simp [qf] at hx; omega
      all_goals simp [qf] at hx
    · rintro (x | x | x | x | x) hx
      · simp [qf] at hx
      · rw [sB0 P]; simpa using (pos P).2.2.2 x
      · rw [sA P n _ _ _ le_rfl]; simpa using (pos P).1
      · rw [sZ P n _ _ _ le_rfl]; simpa using (pos P).2.1
      · rw [sC P n _ _ _ le_rfl]; simpa using (pos P).2.2.1
  · have : univ.map ((Function.Embedding.inl).trans .inr) ⊆ (qf N n n False False False)ᶜ := by
      intro x hx
      obtain ⟨j, -, rfl⟩ := mem_map.1 hx
      have := j.2
      simp [qf]
    have := card_le_card this
    rw [card_map, card_univ, Fintype.card_fin] at this
    omega

end BanOrder
