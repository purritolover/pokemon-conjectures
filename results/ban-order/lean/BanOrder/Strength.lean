import BanOrder.Params

open Finset
namespace BanOrder

variable {θ d ε t : ℝ} {n N : ℕ}

/-- the metagame -/
noncomputable def mg (P : Par θ n N d ε t) : Meta (Q N n) := ofAdv θ (adv n N d ε t) (adv0 P) (adv1 P)

lemma sum_ge' {n : ℕ} (k : ℕ) (hk : k ≤ n) (r : ℝ) {_ : ∀ i : Fin n, Decidable (k ≤ (i : ℕ))} :
    (∑ i : Fin n, if k ≤ (i : ℕ) then r else 0) = (n - k) * r := by
  rw [← sum_ge k hk r]; exact sum_congr rfl fun i _ => by congr

section
open Classical

lemma sI (P : Par θ n N d ε t) : ∀ L i, (mg P).str θ L (.inl i) ≤ 0 := by
  intro L i
  have := P.a.1; have := P.z.1; have := P.c.1; have := P.basic.1
  rw [mg, str_adv]
  refine sum_nonpos fun y _ => ?_
  rcases y with y | y | y | y | y <;> simp only [adv] <;> split_ifs <;>
    first
    | linarith
    | linarith [(P.b y).1]

lemma sA (P : Par θ n N d ε t) : ∀ k a z c, k ≤ n → (mg P).str θ (qf N n k a z c) (.inr (.inr (.inl ())))
    = xa ε + (n - k) * (ε * (3 / 2)) + (if z then cz n ε else 0) + if c then ε * 2 else 0 := by
  intro k a z c hk
  rw [mg, str_adv, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [adv, qf, mem_filter, mem_univ, true_and, reduceCtorEq, ite_false, ite_true]
  simp [P.a.2.2]; rw [sum_ge' k hk]; ring

lemma sZ (P : Par θ n N d ε t) : ∀ k a z c, k ≤ n → (mg P).str θ (qf N n k a z c) (.inr (.inr (.inr (.inl ()))))
    = xz n d ε t + (n - k) * (-d - ε * t) + (if a then -d - cz n ε else 0) + if c then ε else 0 := by
  intro k a z c hk
  rw [mg, str_adv, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [adv, qf, mem_filter, mem_univ, true_and, reduceCtorEq, ite_false, ite_true]
  simp [P.z.2.2]; rw [sum_ge' k hk]; ring

lemma sC (P : Par θ n N d ε t) : ∀ k a z c, k ≤ n → (mg P).str θ (qf N n k a z c) (.inr (.inr (.inr (.inr ()))))
    = xc n d ε + (n - k) * (-d - ε) + (if a then -d - ε * 2 else 0) + if z then -d - ε else 0 := by
  intro k a z c hk
  rw [mg, str_adv, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [adv, qf, mem_filter, mem_univ, true_and, reduceCtorEq, ite_false, ite_true]
  simp [P.c.2.2]; rw [sum_ge' k hk]; ring

lemma rest (P : Par θ n N d ε t) : ∀ (k : ℕ) a z c (j : Fin n), (mg P).str θ (qf N n k a z c) (.inr (.inl j))
    = xb n d ε t j + (∑ i : Fin n, if k ≤ (i : ℕ) then
        (if i = j then 0 else if j < i then ε else -d - ε) else 0)
      + (if a then -d - ε * (3 / 2) else 0) + (if z then ε * t else 0) + if c then ε else 0 := by
  intro k a z c j
  have e : ∀ i : Fin n, (if i = j then (0:ℝ) else
      (if i = j then -(d / 2) else if j < i then ε else -d - ε))
      = if i = j then 0 else if j < i then ε else -d - ε := by
    intro i; split_ifs <;> rfl
  rw [mg, str_adv, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [adv, qf, mem_filter, mem_univ, true_and, reduceCtorEq, ite_false, ite_true,
    Sum.inr.injEq, Sum.inl.injEq, e]
  simp [(P.b j).2.2]; ring

lemma sB (P : Par θ n N d ε t) : ∀ (k : ℕ) a z c (j : Fin n), k ≤ j → (mg P).str θ (qf N n k a z c) (.inr (.inl j))
    = xb n d ε t j + ((n - 1 - j) * ε + (j - k) * (-d - ε))
      + (if a then -d - ε * (3 / 2) else 0) + (if z then ε * t else 0) + if c then ε else 0 := by
  intro k a z c j hk
  rw [rest P, sum_tail k j hk]

lemma sB0 (P : Par θ n N d ε t) : ∀ a z c (j : Fin n), (mg P).str θ (qf N n n a z c) (.inr (.inl j))
    = xb n d ε t j + (if a then -d - ε * (3 / 2) else 0) + (if z then ε * t else 0)
      + if c then ε else 0 := by
  intro a z c j
  rw [rest P, sum_eq_zero, add_zero]
  intro i _; have := i.2; rw [ite_eq_right (by omega)]

end

end BanOrder
