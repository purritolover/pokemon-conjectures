import Retest.Statement

open Finset
namespace Retest

theorem tweakPaysOnlyAfterOvershoot : TweakPaysOnlyAfterOvershoot := by
  intro a g b M ha hg hb hw
  obtain ⟨e, he⟩ : ∃ e, e = a - 1 / 2 := ⟨_, rfl⟩
  have e0 : 0 < e := by linarith
  obtain rfl : a = 1 / 2 + e := by linarith
  have D0 : 0 < b + g + (1 / 2 + e - 1 / 2) := by linarith
  refine ⟨⟨![b / (b + g + e), g / (b + g + e), e / (b + g + e)], ⟨?_, ?_⟩, by simp, ?_⟩, ?_, ?_⟩
  · intro i; fin_cases i <;> simp <;> positivity
  · simp [Fin.sum_univ_three]; field_simp
  · intro j _
    fin_cases j <;> simp [Meta.rate, hw, tweakTable, Fin.sum_univ_three] <;> apply le_of_eq <;>
      field_simp <;> ring
  · rintro p ⟨⟨-, h1⟩, -, h⟩
    have r0 := h 0 (mem_univ _)
    have r1 := h 1 (mem_univ _)
    have r2 := h 2 (mem_univ _)
    simp [Meta.rate, hw, tweakTable, Fin.sum_univ_three] at r0 r1 r2 h1
    have c0 : e * p 1 ≤ g * p 2 := by linarith
    have c1 : b * p 2 ≤ e * p 0 := by linarith
    have c2 : g * p 0 ≤ b * p 1 := by linarith
    have k1 : b * p 1 ≤ g * p 0 := by
      have := mul_le_mul_of_nonneg_left c0 hb.le
      have := mul_le_mul_of_nonneg_left c1 hg.le
      exact le_of_mul_le_mul_left (by linarith : e * (b * p 1) ≤ e * (g * p 0)) e0
    have k2 : e * p 0 ≤ b * p 2 := by
      have := mul_le_mul_of_nonneg_left c2 e0.le
      have := mul_le_mul_of_nonneg_left c0 hb.le
      exact le_of_mul_le_mul_left (by linarith : g * (e * p 0) ≤ g * (b * p 2)) hg
    rw [eq_div_iff D0.ne']
    linear_combination b * h1 + (le_antisymm c2 k1) + (le_antisymm k2 c1)
  · intro s
    rw [div_lt_iff₀ D0]
    simp only [hw, tweakTable]
    simp
    constructor <;> intro h <;> linarith

end Retest
