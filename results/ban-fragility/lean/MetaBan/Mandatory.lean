import MetaBan.MostUsed

open Finset

set_option linter.unusedSectionVars false

namespace MetaBan
namespace Meta

/-- Teams `0, 1, 2` in a cycle, and a cycle `F` of `2 * m + 1` teams that lose to `0` and `1` and
beat `2`. -/
def gate (m : ℕ) : Meta (Fin 3 ⊕ ZMod (2 * m + 1)) where
  beats a b := match a, b with
    | .inl i, .inl j => decide (j = i + 1)
    | .inl i, .inr _ => decide (i ≠ 2)
    | .inr _, .inl j => decide (j = 2)
    | .inr i, .inr j => ahead m (j - i)
  irrefl a := by
    rcases a with i | i
    · fin_cases i <;> rfl
    · simp [ahead_zero]
  clear a b hab := by
    rcases a with i | i <;> rcases b with j | j
    · have : ∀ i j : Fin 3, i ≠ j → decide (j = i + 1) = !decide (i = j + 1) := by decide
      exact this i j fun h => hab (by rw [h])
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
    · have : j - i ≠ 0 := fun h => hab (by rw [sub_eq_zero.1 h])
      simpa using ahead_neg this

theorem gate_cycle (m : ℕ) (i j : ZMod (2 * m + 1)) :
    (gate m).score (.inr i) (.inr j) = (hub m).score (.inr i) (.inr j) := by
  simp [score, gate, hub]

noncomputable def gateX (m : ℕ) : Fin 3 ⊕ ZMod (2 * m + 1) → ℝ :=
  Sum.elim (fun _ => 1 / 3) fun _ => 0

noncomputable def gateF (m : ℕ) : Fin 3 ⊕ ZMod (2 * m + 1) → ℝ :=
  Sum.elim (fun _ => 0) fun _ => 1 / (2 * m + 1)

theorem gate_optimal (m : ℕ) : (gate m).IsOptimal univ (gateX m) := by
  refine ⟨fun a => ?_, by simp, ?_, fun b _ => ?_⟩
  · rcases a with a | a <;> simp only [gateX, Sum.elim_inl, Sum.elim_inr] <;> norm_num
  · simp [gateX, Fintype.sum_sum_type]
  · rw [Fintype.sum_sum_type, Fin.sum_univ_three]
    simp only [gateX, Sum.elim_inl, Sum.elim_inr, zero_mul, sum_const_zero, add_zero]
    rcases b with b | b
    · fin_cases b <;> simp [score, gate]
    · simp [score, gate]

theorem gate_ban (m : ℕ) (A : Finset (Fin 3 ⊕ ZMod (2 * m + 1))) (hF : ∀ i, .inr i ∈ A)
    (h0 : .inl 0 ∉ A) (h1 : .inl 1 ∉ A) : (gate m).IsOptimal A (gateF m) := by
  have hm : (2 * m + 1 : ℝ) ≠ 0 := by positivity
  refine ⟨fun a => ?_, fun a ha => ?_, ?_, fun b hb => ?_⟩
  · rcases a with a | a <;> simp only [gateF, Sum.elim_inl, Sum.elim_inr] <;> positivity
  · rcases a with a | a
    · rfl
    · exact absurd (hF a) ha
  · simp [gateF, Fintype.sum_sum_type, ZMod.card, hm]
  · rw [Fintype.sum_sum_type]
    simp only [gateF, Sum.elim_inl, Sum.elim_inr, zero_mul, sum_const_zero, zero_add]
    rcases b with b | b
    · fin_cases b
      · exact absurd hb h0
      · exact absurd hb h1
      · refine sum_nonneg fun i _ => mul_nonneg (by positivity) ?_
        simp [score, gate]
    · simp only [gate_cycle]; rw [cycle_sum_real]

theorem gateX_card (m : ℕ) : #{T | gateX m T ≠ 0} = 3 := by
  have : ({T | gateX m T ≠ 0} : Finset (Fin 3 ⊕ ZMod (2 * m + 1)))
      = univ.map Function.Embedding.inl := by
    ext a; rcases a with a | a <;> simp [gateX]
  rw [this, card_map, card_univ, Fintype.card_fin]

theorem gateF_card (m : ℕ) : #{T | gateF m T ≠ 0} = 2 * m + 1 := by
  have hm : (2 * m + 1 : ℝ) ≠ 0 := by positivity
  have : ({T | gateF m T ≠ 0} : Finset (Fin 3 ⊕ ZMod (2 * m + 1)))
      = univ.map Function.Embedding.inr := by
    ext a; rcases a with a | a <;> simp [gateF, hm]
  rw [this, card_map, card_univ, ZMod.card]

/-- Which shared Pokémon a team has: `0` is the one to be banned, `1` becomes mandatory. -/
def label {m : ℕ} : Fin 3 ⊕ ZMod (2 * m + 1) → Fin 3 :=
  Sum.elim (fun i => if i = 2 then 2 else 0) fun _ => 1

end Meta

open Meta

theorem canBecomeMandatory : CanBecomeMandatory := by
  intro k m hk
  have hm : (2 * m + 1 : ℝ) ≠ 0 := by positivity
  let I := Fin 3 ⊕ ZMod (2 * m + 1)
  let roster : I → Finset (Fin 3 ⊕ I × Fin k) := fun i =>
    ({label i} : Finset (Fin 3)).disjSum (({i} : Finset I) ×ˢ univ)
  have hl : ∀ s i, Sum.inl s ∈ roster i ↔ s = label i := by intro s i; simp [roster]
  refine ⟨I, Fin 3 ⊕ I × Fin k, inferInstance, inferInstance, inferInstance, gate m, roster,
    gateX m, gateF m, .inl 0, .inl 1, fun T => ?_, fun i j h => ?_, gate_optimal m, ?_, ?_,
    gate_ban m _ (fun i => ?_) ?_ ?_, ?_, ?_⟩
  · simp [roster, card_disjSum]; ring
  · have h1 : Sum.inr (i, (⟨0, hk⟩ : Fin k)) ∈ roster j := by rw [← h]; simp [roster]
    have h2 : j = i ∨ i = j := by simpa [roster, eq_comm] using h1
    exact h2.elim Eq.symm id
  · exact gateX_card m
  · refine sum_eq_zero fun T hT => ?_
    have h1 := (hl 1 T).1 (mem_filter.1 hT).2
    rcases T with a | a
    · exfalso; revert h1; simp only [label, Sum.elim_inl]; split_ifs <;> simp
    · rfl
  · rw [mem_filter, hl]; simp [label]
  · rw [mem_filter, hl]; simp [label]
  · rw [mem_filter, hl]; simp [label]
  · exact gateF_card m
  · have ht := (gate_ban m (univ.map Function.Embedding.inr) (by simp) (by simp) (by simp)).total
    rw [← ht, usage]
    refine sum_subset (subset_univ _) fun T _ hT => ?_
    rcases T with a | a
    · rfl
    · exact (hT (by rw [mem_filter]; exact ⟨mem_univ _, (hl 1 (.inr a)).2 rfl⟩)).elim

theorem mandatoryLimit : MandatoryLimit := by
  intro V P _ _ _ M roster x q c g j hx hq hj hg
  have key : ∀ N : ℕ, 0 < N → (∀ a, ∃ z : ℤ, (N : ℝ) * q a = z) →
      1 ≤ usage roster x g + (N + 1) * usage roster x c := by
    intro N hN0 hN
    have hw := weight_le hx hq hN0 hN
    have hA : ∑ T ∈ ({T | c ∉ roster T} : Finset V)ᶜ, x T = usage roster x c := by
      rw [usage]; exact sum_congr (by ext T; simp) fun _ _ => rfl
    rw [hA] at hw
    have h1 : ∑ T ∈ supp q, x T ≤ usage roster x g :=
      sum_le_sum_of_subset_of_nonneg
        (fun T hT => mem_filter.2 ⟨mem_univ _, hg T (mem_supp.1 hT)⟩) fun T _ _ => hx.nonneg T
    have h2 := sum_add_sum_compl (supp q) x
    rw [hx.total] at h2
    linarith
  have hc : 0 ≤ usage roster x c := sum_nonneg fun T _ => hx.nonneg T
  constructor
  · obtain ⟨N, hN0, hN1, hN2⟩ := hq.exists_denom
    have h1 : (N : ℝ) ≤ j.factorial := by
      exact_mod_cast hN1.trans (Nat.factorial_le hj)
    nlinarith [key N hN0 hN2]
  · rintro rfl
    have hodd : Odd #(supp q) := hq.odd
    have hj' : #(supp q) ≤ 3 := hj
    have : #(supp q) = 1 ∨ #(supp q) = 3 := by rcases hodd with ⟨m, hm⟩; omega
    rcases this with h | h
    · have := key 1 one_pos (hq.one_int h); push_cast at this; linarith
    · have := key 3 three_pos (hq.three_int h); push_cast at this; linarith

end MetaBan

#print axioms MetaBan.optimalExistsUnique
#print axioms MetaBan.pokemonBound
#print axioms MetaBan.pokemonGeneralBound
#print axioms MetaBan.pokemonBoundReached
#print axioms MetaBan.mostUsedNoLimit
#print axioms MetaBan.canBecomeMandatory
#print axioms MetaBan.mandatoryLimit
#print axioms MetaBan.classification
#print axioms MetaBan.generalBound
#print axioms MetaBan.balancedExamples
