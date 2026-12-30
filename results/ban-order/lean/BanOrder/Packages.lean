import BanOrder.Tools

open Finset
namespace BanOrder

/-- field, abusers, culprit -/
abbrev P (N n : ℕ) := Fin N ⊕ Fin n ⊕ Unit

open Classical in
noncomputable def pf (N n k : ℕ) (c : Prop) : Finset (P N n) := univ.filter fun
  | .inl _ => True
  | .inr (.inl j) => k ≤ (j : ℕ)
  | .inr (.inr _) => c

set_option maxHeartbeats 2000000 in
theorem smallPackagesFail : SmallPackagesFail := by
  intro θ h h1 n₀
  obtain ⟨n, hn, hn2⟩ : ∃ n : ℕ, n₀ ≤ n ∧ 2 ≤ n := ⟨n₀ + 2, by omega, by omega⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (((n : ℝ) + n) / (1 - θ))
  have hN1 : (n : ℝ) + n < N * (1 - θ) := (div_lt_iff₀ (by linarith)).1 hN
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hN0 : (0 : ℝ) < N := by by_contra hc; nlinarith
  have hNn : (n : ℝ) < N := by nlinarith
  set d := 2 * θ - 1 with hd
  have hd0 : 0 < d := by linarith
  set u := ((n : ℝ) - 1) * (d / 2) / N with hu
  have u1 : N * u = ((n : ℝ) - 1) * (d / 2) := by rw [hu]; field_simp
  have u0 : 0 < u := by rw [hu]; apply div_pos _ hN0; nlinarith
  have u2 : u ≤ 1 - θ := by rw [hu, div_le_iff₀ hN0]; nlinarith
  let m : P N n → P N n → ℝ
    | .inl _, .inl _ => -(d / 2)
    | .inl _, .inr (.inl _) => -d - u
    | .inl _, .inr (.inr _) => -θ
    | .inr (.inl _), .inl _ => u
    | .inr (.inr _), .inl _ => 1 - θ
    | .inr (.inl _), .inr (.inl _) => -(d / 2)
    | .inr (.inl _), .inr (.inr _) => 1 - θ
    | .inr (.inr _), .inr (.inl _) => -θ
    | .inr (.inr _), .inr (.inr _) => -(d / 2)
  have m0 : ∀ x y, 0 ≤ θ + m x y := by
    rintro (x | x | x) (y | y | y) <;> simp only [m] <;> linarith
  have m1 : ∀ x y, m x y + m y x = 1 - 2 * θ := by
    rintro (x | x | x) (y | y | y) <;> simp only [m] <;> linarith
  set M := ofAdv θ m m0 m1 with hM
  have hθ : 0 ≤ θ := by linarith
  have sI : ∀ L i, M.str θ L (.inl i) ≤ 0 := by
    intro L i
    rw [str_adv]
    refine sum_nonpos fun y _ => ?_
    rcases y with y | y | y <;> simp only [m] <;> split_ifs <;> linarith
  -- strengths in an arbitrary format
  have sB : ∀ L j, .inr (.inl j) ∈ L → M.str θ L (.inr (.inl j))
      = #{i | (.inl i : P N n) ∈ L} * u - (#{i | (.inr (.inl i) : P N n) ∈ L} - 1) * (d / 2)
        + if (.inr (.inr ()) : P N n) ∈ L then 1 - θ else 0 := by
    intro L j hj
    have e : ∀ i : Fin n, (if (.inr (.inl i) : P N n) ∈ L then (if i = j then 0 else -(d / 2)) else 0)
        = (if (.inr (.inl i) : P N n) ∈ L then -(d / 2) else 0) + if i = j then d / 2 else 0 := by
      intro i
      by_cases hi : i = j
      · subst hi; simp [hj]
      · simp [hi]
    rw [str_adv, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [m, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, ite_false, e,
      sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, filter_eq', mem_univ, ite_true,
      card_singleton, univ_unique, PUnit.default_eq_unit, sum_singleton, Nat.cast_one]
    split_ifs with hc <;> simp [filter_singleton, hc] <;> ring
  have sC : ∀ L, M.str θ L (.inr (.inr ()))
      = #{i | (.inl i : P N n) ∈ L} * (1 - θ) - #{i | (.inr (.inl i) : P N n) ∈ L} * θ := by
    intro L
    rw [str_adv, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [m, reduceCtorEq, ite_false,
      ← sum_filter, sum_const, nsmul_eq_mul]
    simp; ring
  have cI : ∀ k (c : Prop), (#{i | (.inl i : P N n) ∈ pf N n k c} : ℝ) = N := by
    intro k c; simp [pf]
  have cB : ∀ k (c : Prop), k ≤ n →
      (#{i | (.inr (.inl i) : P N n) ∈ pf N n k c} : ℝ) = n - k := by
    intro k c hk
    have := sum_ge k hk 1
    simp only [pf, mem_filter, mem_univ, true_and]
    simpa [← sum_filter] using this
  have huniv : (univ : Finset (P N n)) = pf N n 0 True := by
    ext (x | x | x) <;> simp [pf]
  have hgood : (univ : Finset (P N n)).erase (.inr (.inr ())) = pf N n 0 False := by
    ext (x | x | x) <;> simp [pf]
  have hcs : ∀ k, k ≤ n → 0 < M.str θ (pf N n k True) (.inr (.inr ())) := by
    intro k hk
    rw [sC, cI, cB k _ hk]
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hpath : ∀ k, k ≤ n →
      Relation.ReflTransGen (M.Ban θ) (pf N n 0 True) (pf N n k True) := by
    intro k
    induction k with
    | zero => intro _; exact .refl
    | succ k ih =>
      intro hk
      refine (ih (by omega)).tail ⟨.inr (.inl ⟨k, by omega⟩), ?_, ?_⟩
      · have hm : (.inr (.inl ⟨k, by omega⟩) : P N n) ∈ pf N n k True := by simp [pf]
        rw [tooStrong_iff M hθ, sB _ _ hm, cI, cB k _ (by omega), ite_eq_left (by simp [pf]), u1]
        refine ⟨hm, ?_⟩
        have : (0:ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith
      · ext (x | x | x)
        · simp [pf]
        · simp only [pf, mem_filter, mem_univ, true_and, mem_erase, ne_eq, Sum.inr.injEq,
            Sum.inl.injEq, Fin.ext_iff]; omega
        · simp [pf]
  have hlast : M.Ban θ (pf N n n True) (pf N n n False) := by
    refine ⟨.inr (.inr ()), (tooStrong_iff M hθ _ _).2 ⟨by simp [pf], hcs n le_rfl⟩, ?_⟩
    ext (x | x | x) <;> simp [pf]
  have pack : ∀ L, (L \ pf N n n False).Nonempty → #(symmDiff L (pf N n n False)) < n →
      ∃ x, M.TooStrong θ L x := by
    intro L ⟨x, hx⟩ hc
    set q := #{i | (.inl i : P N n) ∉ L} with hq
    set p := #{i | (.inr (.inl i) : P N n) ∈ L} with hp
    have hqN : #{i | (.inl i : P N n) ∈ L} + q = N := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin N)))
        (fun i => (.inl i : P N n) ∈ L)
      simpa using this
    have hpq : q + p ≤ #(symmDiff L (pf N n n False)) := by
      rw [hq, hp, ← card_disjSum]
      refine card_le_card_of_injOn
        (fun | .inl i => .inl i | .inr j => .inr (.inl j)) ?_ ?_
      · rintro (i | j) hi
        · have hi := (mem_filter.1 (mem_coe.1 (inl_mem_disjSum.1 (mem_coe.1 hi)))).2
          rw [mem_coe, mem_symmDiff]; simp [pf, hi]
        · have := j.2
          have hi := (mem_filter.1 (mem_coe.1 (inr_mem_disjSum.1 (mem_coe.1 hi)))).2
          rw [mem_coe, mem_symmDiff]; simp [pf, hi]
      · rintro (i | i) _ (j | j) _ hij <;> simp_all
    have r1 : (#{i | (.inl i : P N n) ∈ L} : ℝ) + q = N := by exact_mod_cast hqN
    have r2 : (q : ℝ) + p + 1 ≤ n := by exact_mod_cast (by omega : q + p + 1 ≤ n)
    have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have p0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    by_cases hcL : (.inr (.inr ()) : P N n) ∈ L
    · refine ⟨_, (tooStrong_iff M hθ _ _).2 ⟨hcL, ?_⟩⟩
      rw [sC, ← hp, (by linarith : (#{i | (.inl i : P N n) ∈ L} : ℝ) = N - q)]
      nlinarith
    · obtain ⟨j, hj⟩ : ∃ j, (.inr (.inl j) : P N n) ∈ L := by
        rcases x with x | x | x
        · simp [pf] at hx
        · exact ⟨x, (mem_sdiff.1 hx).1⟩
        · exact absurd (mem_sdiff.1 hx).1 hcL
      refine ⟨_, (tooStrong_iff M hθ _ _).2 ⟨hj, ?_⟩⟩
      rw [sB _ _ hj, ite_eq_right hcL, ← hp, (by linarith : (#{i | (.inl i : P N n) ∈ L} : ℝ) = N - q)]
      have key : (N - q) * u - (p - 1) * (d / 2) ≥ (d / 2) * (1 + q - q * ((n - 1) / N)) := by
        have : q * u = (d / 2) * (q * ((n - 1) / N)) := by rw [hu]; ring
        rw [sub_mul, u1, this]; nlinarith
      have : q * (((n : ℝ) - 1) / N) ≤ q * 1 :=
        mul_le_mul_of_nonneg_left (by rw [div_le_one hN0]; linarith) q0
      nlinarith
  refine ⟨P N n, inferInstance, inferInstance, M, .inr (.inr ()), pf N n n False, fun _ => rfl,
    ?_, ?_, ?_, ?_, ?_, fun L a b => pack L a (by omega)⟩
  · rw [huniv, tooStrong_iff M hθ]; exact ⟨by simp [pf], hcs 0 (by omega)⟩
  · rw [hgood, final_iff M hθ]
    constructor
    · rintro (x | x | x) hx
      · exact sI _ _
      · rw [sB _ _ hx, cI, cB 0 _ (by omega), ite_eq_right (by simp [pf]), u1]; simp
      · simp [pf] at hx
    · rintro (x | x | x) hx
      · simp [pf] at hx
      · simp [pf] at hx
      · rw [sC, cI, cB 0 _ (by omega)]; push_cast; nlinarith
  · rw [huniv]; exact (hpath n le_rfl).tail hlast
  · rw [final_iff M hθ]
    constructor
    · rintro (x | x | x) hx
      · exact sI _ _
      · exfalso; have := x.2; simp [pf] at hx; omega
      · simp [pf] at hx
    · rintro (x | x | x) hx
      · simp [pf] at hx
      · rw [← str_insert, sB _ _ (mem_insert_self _ _)]
        have a1 : (#{i | (.inl i : P N n) ∈ insert (.inr (.inl x)) (pf N n n False)} : ℝ) = N := by
          simp [pf]
        have a2 : (#{i | (.inr (.inl i) : P N n) ∈ insert (.inr (.inl x)) (pf N n n False)} : ℝ)
            = 1 := by
          have : (univ.filter fun i => (.inr (.inl i) : P N n) ∈
              insert (.inr (.inl x)) (pf N n n False)) = {x} := by
            ext i; have := i.2; simp [pf]
          rw [this]; simp
        rw [a1, a2, u1, ite_eq_right (by simp [pf])]
        nlinarith
      · rw [sC, cI, cB n _ le_rfl]; nlinarith
  · have : univ.map ((Function.Embedding.inl).trans .inr) ⊆ (pf N n n False)ᶜ := by
      intro x hx
      obtain ⟨j, -, rfl⟩ := mem_map.1 hx
      have := j.2
      simp [pf]
    have := card_le_card this
    rw [card_map, card_univ, Fintype.card_fin] at this
    omega

end BanOrder
