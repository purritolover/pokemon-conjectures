import Retest.Statement

open Finset
namespace Retest
variable {V : Type} [Fintype V]

lemma rate_swap (M : Meta V) {p q : V → ℝ} (hp : IsMix p) (hq : IsMix q) :
    ∑ j, q j * M.rate p j + ∑ j, p j * M.rate q j = 1 := by
  have h1 : ∑ j, q j * M.rate p j = ∑ i, ∑ j, p i * q j * M.w i j := by
    simp only [Meta.rate, mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have h2 : ∑ j, p j * M.rate q j = ∑ i, ∑ j, p i * q j * M.w j i := by
    simp only [Meta.rate, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [h1, h2, ← sum_add_distrib]
  simp only [← sum_add_distrib, ← mul_add, M.pair, mul_one, ← mul_sum, hq.2, hp.2]

/-- a settled mix is not beaten by any mix of legal teams -/
lemma settled_mix [DecidableEq V] (M : Meta V) {L : Finset V} {p q : V → ℝ} (hp : M.Settled L p) (hq : IsMix q)
    (hL : ∀ i, i ∉ L → q i = 0) : ∑ j, p j * M.rate q j ≤ 1 / 2 := by
  have h := rate_swap M hp.1 hq
  have : ∑ j, q j * (1 / 2) ≤ ∑ j, q j * M.rate p j := by
    refine sum_le_sum fun j _ => ?_
    by_cases hj : j ∈ L
    · exact mul_le_mul_of_nonneg_left (hp.2.2 j hj) (hq.1 j)
    · simp [hL j hj]
  rw [← sum_mul, hq.2] at this
  linarith

theorem answerCapsUsage : AnswerCapsUsage := by
  intro V _ _ M T c g b hg hb hc p hp
  have h := settled_mix M hp hc.1 (by simp)
  have h2 : ∑ j, p j * (1 / 2 - b + if j ∈ T then g + b else 0) ≤ ∑ j, p j * M.rate c j := by
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hp.1.1 j)
    split_ifs with hj
    · linarith [hc.2.1 j hj]
    · linarith [hc.2.2 j hj]
  have h3 : ∑ j, p j * (1 / 2 - b + if j ∈ T then g + b else 0)
      = (1 / 2 - b) + (∑ i ∈ T, p i) * (g + b) := by
    simp only [mul_add, sum_add_distrib, ← sum_mul, hp.1.2, mul_ite, mul_zero, sum_ite_mem,
      univ_inter]
    ring
  rw [le_div_iff₀ (by linarith)]
  linarith

end Retest
