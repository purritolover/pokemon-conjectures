import MetaBan.Bound

open Finset

set_option linter.unusedSectionVars false

namespace MetaBan
variable {V : Type} [Fintype V] [DecidableEq V] {M : Meta V}

namespace Meta

/-- The even mixture of the teams in `S`. -/
noncomputable def even (S : Finset V) : V → ℝ := fun a => if a ∈ S then (1 : ℝ) / #S else 0

theorem pay_even (S : Finset V) (b : V) :
    M.pay (even S) b = ((∑ a ∈ S, M.score a b : ℤ) : ℝ) / #S := by
  simp only [pay, even, ite_mul, zero_mul, sum_ite_mem, univ_inter]
  push_cast
  rw [sum_div]
  exact sum_congr rfl fun a _ => by ring

theorem even_optimal {S A : Finset V} (hS : S.Nonempty) (hSA : S ⊆ A)
    (h : ∀ b ∈ A, 0 ≤ ∑ a ∈ S, M.score a b) : M.IsOptimal A (even S) := by
  have hc : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
  refine ⟨fun a => ?_, fun a ha => ?_, ?_, fun b hb => ?_⟩
  · unfold even; split_ifs <;> positivity
  · have : a ∉ S := fun h => ha (hSA h)
    simp [even, this]
  · simp [even, sum_ite_mem, hc.ne']
  · have := pay_even (M := M) S b
    rw [pay] at this
    rw [this]
    exact div_nonneg (by exact_mod_cast h b hb) hc.le

theorem supp_even {S : Finset V} (hS : S.Nonempty) : supp (even S) = S := by
  have : #S ≠ 0 := hS.card_pos.ne'
  ext a; simp [mem_supp, even, this]

theorem sum_score (S : Finset V) (b : V) :
    ∑ a ∈ S, M.score a b
      = (#{a ∈ S | M.beats a b} : ℤ) - #{a ∈ S | M.beats b a} := by
  simp [score, sum_sub_distrib]

theorem card_split (S : Finset V) (b : V) :
    #{a ∈ S | M.beats a b} + #{a ∈ S | M.beats b a} = #(S.erase b) := by
  rw [← card_union_of_disjoint]
  · congr 1; ext a
    simp only [mem_union, mem_filter, mem_erase]
    by_cases h : a = b
    · subst h; simp [M.irrefl]
    · have := M.clear a b h
      cases hb : M.beats b a <;> simp [this, hb, h]
  · rw [disjoint_left]
    intro a h1 h2
    simp only [mem_filter] at h1 h2
    by_cases h : a = b
    · subst h; simp [M.irrefl] at h1
    · have := M.clear a b h; simp [h1.2, h2.2] at this

end Meta

open Meta

theorem balancedExamples : BalancedExamples := by
  intro V _ _ _ M t hdeg hcom
  -- the number of teams
  have hall : ∀ b, (#{a | M.beats a b} : ℤ) + (2 * t + 1) + 1 = Fintype.card V := by
    intro b
    have := card_split (M := M) univ b
    rw [hdeg b, card_erase_of_mem (mem_univ b), card_univ] at this
    have : 0 < Fintype.card V := Fintype.card_pos
    omega
  have hz : ∑ b, ∑ a, M.score a b = 0 := by
    have h1 : ∑ b, ∑ a, M.score a b = - ∑ b, ∑ a, M.score a b := by
      conv_lhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun b _ => by rw [M.score_skew b a]
    linarith
  have hcard : Fintype.card V = 4 * t + 3 := by
    have h1 : ∀ b, ∑ a, M.score a b = (Fintype.card V : ℤ) - (4 * t + 3) := by
      intro b; rw [sum_score, hdeg b]; push_cast; linarith [hall b]
    simp only [h1, sum_const, card_univ, nsmul_eq_mul] at hz
    have h2 : ((Fintype.card V : ℕ) : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have := (mul_eq_zero.1 hz).resolve_left h2
    omega
  refine ⟨hcard, ⟨even univ, even_optimal univ_nonempty subset_rfl ?_, ?_⟩, fun v => ?_⟩
  · intro b _
    rw [sum_score, hdeg b]
    have := hall b
    push_cast; omega
  · intro a
    have : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    simp [even, this]
  · set S : Finset V := {a | M.beats v a} with hS
    have hSc : #S = 2 * t + 1 := hdeg v
    have hSn : S.Nonempty := card_pos.1 (by omega)
    refine ⟨even S, even_optimal hSn ?_ ?_, ?_⟩
    · intro a ha
      refine mem_erase.2 ⟨?_, mem_univ a⟩
      rintro rfl
      simp [hS, M.irrefl] at ha
    · intro b hb
      have hbv : v ≠ b := (mem_erase.1 hb).1.symm
      have h1 : #{a ∈ S | M.beats b a} = t := by
        rw [hS, filter_filter]; exact hcom v b hbv
      have h2 := card_split (M := M) S b
      have h3 : #S - 1 ≤ #(S.erase b) := pred_card_le_card_erase
      rw [sum_score, h1]
      omega
    · have := supp_even hSn
      unfold supp at this
      rw [this, hSc]

end MetaBan
