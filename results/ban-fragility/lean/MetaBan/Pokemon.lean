import MetaBan.Main

open Finset

set_option linter.unusedSectionVars false

namespace MetaBan
variable {V : Type} [Fintype V] [DecidableEq V] {M : Meta V}
variable {P : Type} [Fintype P] [DecidableEq P]

namespace Meta

/-- After a ban of the teams outside `A`, the teams that go out of use have weight at most `N + 1`
times the weight of the banned teams. -/
theorem weight_le {x q : V → ℝ} {A : Finset V} (hx : M.IsOptimal univ x) (hq : M.IsOptimal A q)
    {N : ℕ} (hN0 : 0 < N) (hN : ∀ a, ∃ z : ℤ, (N : ℝ) * q a = z) :
    ∑ T ∈ (supp q)ᶜ, x T ≤ (N + 1) * ∑ T ∈ Aᶜ, x T := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have h0 : ∑ T, x T * M.pay q T ≤ 0 := by
    rw [M.pay_skew]
    exact neg_nonpos.2 (sum_nonneg fun a _ => mul_nonneg (hq.nonneg a) (hx.pay_nonneg (mem_univ a)))
  have key : ∀ T, (if T ∈ (supp q)ᶜ then x T else 0) - (N + 1) * (if T ∈ Aᶜ then x T else 0)
      ≤ N * (x T * M.pay q T) := by
    intro T
    have hxT := hx.nonneg T
    by_cases hS : T ∈ supp q
    · have hA := supp_subset hq hS
      simp [hS, hA, hq.pay_eq_zero hq (mem_supp.1 hS)]
    · by_cases hA : T ∈ A
      · obtain ⟨z, hz⟩ := pay_int (M := M) hN T
        have h3 : 0 < N * M.pay q T := mul_pos hNr (lt_of_le_of_ne (hq.pay_nonneg hA)
          (hq.pay_ne_zero (by simpa [mem_supp] using hS)).symm)
        have h4 : 1 ≤ N * M.pay q T := by
          rw [hz] at h3 ⊢; exact_mod_cast h3
        simp only [mem_compl, hS, hA, not_false_eq_true, not_true_eq_false, if_true, if_false]
        nlinarith
      · simp only [mem_compl, hS, hA, not_false_eq_true, if_true]
        nlinarith [hq.neg_one_le_pay (b := T), mul_nonneg hNr.le hxT]
  have h1 := sum_le_sum fun T (_ : T ∈ univ) => key T
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_ite_mem, sum_ite_mem, univ_inter, univ_inter] at h1
  nlinarith

/-- Counting the used Pokémon: those on teams in `S`, and those that live off the other teams. -/
theorem count {roster : V → Finset P} {k : ℕ} (hk : ∀ T, #(roster T) ≤ k) {x : V → ℝ}
    (hx : ∀ T, 0 ≤ x T) (S : Finset V) {e : ℝ} (he : 0 < e)
    (hmin : ∀ c, 0 < usage roster x c → e ≤ usage roster x c) (n : ℕ)
    (hW : ∑ T ∈ Sᶜ, x T ≤ n * e) :
    #{c | 0 < usage roster x c} ≤ (#S + n) * k := by
  set U : Finset P := {c | 0 < usage roster x c} with hU
  set O : Finset P := U \ S.biUnion roster with hO
  have h1 : #(S.biUnion roster) ≤ #S * k := card_biUnion_le_card_mul _ _ _ fun T _ => hk T
  have h2 : #O ≤ n * k := by
    have h3 : ∀ c ∈ O, e ≤ ∑ T ∈ Sᶜ, if c ∈ roster T then x T else 0 := by
      intro c hc
      obtain ⟨hcU, hcS⟩ := mem_sdiff.1 hc
      refine (hmin c (by simpa [hU] using hcU)).trans (le_of_eq ?_)
      rw [usage, sum_filter]
      refine (sum_subset (subset_univ _) fun T _ hT => if_neg fun h => hcS ?_).symm
      exact mem_biUnion.2 ⟨T, by simpa using hT, h⟩
    have h4 : (#O : ℝ) * e ≤ k * ∑ T ∈ Sᶜ, x T := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum h3).trans ?_
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun T _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hx T)
      have : #{c ∈ O | c ∈ roster T} ≤ #(roster T) :=
        card_le_card fun c hc => (mem_filter.1 hc).2
      exact_mod_cast this.trans (hk T)
    have h5 : (#O : ℝ) * e ≤ (n * k : ℕ) * e := by
      push_cast
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact_mod_cast le_of_mul_le_mul_right h5 he
  have h6 : #U ≤ #O + #(S.biUnion roster) := by
    rw [hO]; exact card_le_card_sdiff_add_card
  calc #U ≤ n * k + #S * k := by omega
    _ = (#S + n) * k := by ring

/-- The common part of both bounds. `N` is a common denominator for the strategy after the ban. -/
theorem pokemon_bound {roster : V → Finset P} {k j B : ℕ} {x : V → ℝ}
    (hk : ∀ T, #(roster T) ≤ k) (hx : M.IsOptimal univ x) (hF : M.PokemonFragile roster x j)
    (hB : 1 ≤ B)
    (hden : ∀ (A : Finset V) (q : V → ℝ), M.IsOptimal A q → #(supp q) ≤ j →
      ∃ N : ℕ, 0 < N ∧ (∀ a, ∃ z : ℤ, (N : ℝ) * q a = z) ∧ #(supp q) + (N + 1) ≤ B) :
    #{c | 0 < usage roster x c} ≤ B * k := by
  rcases ({c | 0 < usage roster x c} : Finset P).eq_empty_or_nonempty with h0 | h0
  · simp [h0]
  obtain ⟨c, hc, hmin⟩ := exists_min_image _ (usage roster x) h0
  have hc : 0 < usage roster x c := by simpa using hc
  have hmin : ∀ d, 0 < usage roster x d → usage roster x c ≤ usage roster x d :=
    fun d hd => hmin d (by simpa using hd)
  rcases hF c hc with hall | ⟨q, hq, hj⟩
  · have h1 : usage roster x c = 1 := by
      rw [usage, filter_true_of_mem fun T _ => hall T, hx.total]
    have := count hk hx.nonneg ∅ hc hmin 1 (by simp [hx.total, h1])
    exact this.trans (Nat.mul_le_mul_right k (by simpa using hB))
  · obtain ⟨N, hN0, hN, hNB⟩ := hden _ q hq hj
    have hw := weight_le hx hq hN0 hN
    have hA : ∑ T ∈ ({T | c ∉ roster T} : Finset V)ᶜ, x T = usage roster x c := by
      rw [usage]; exact sum_congr (by ext T; simp) fun _ _ => rfl
    rw [hA] at hw
    exact (count hk hx.nonneg (supp q) hc hmin (N + 1) (by push_cast; exact hw)).trans
      (Nat.mul_le_mul_right k hNB)

end Meta

open Meta

theorem pokemonBound : PokemonBound := by
  intro V P _ _ _ _ M roster k x hk hx hF
  refine pokemon_bound hk hx hF (by norm_num) fun A q hq hj => ?_
  have hodd : Odd #(supp q) := hq.odd
  have : #(supp q) = 1 ∨ #(supp q) = 3 := by rcases hodd with ⟨m, hm⟩; omega
  rcases this with h | h
  · exact ⟨1, one_pos, hq.one_int h, by omega⟩
  · exact ⟨3, three_pos, hq.three_int h, by omega⟩

theorem pokemonGeneralBound : PokemonGeneralBound := by
  intro V P _ _ _ _ M roster k j x hk hx hF
  refine pokemon_bound hk hx hF (by omega) fun A q hq hj => ?_
  obtain ⟨N, hN0, hN1, hN2⟩ := hq.exists_denom
  have := Nat.factorial_le hj
  exact ⟨N, hN0, hN2, by omega⟩

/-! ## The example -/

/-- `seven`, with extra teams that lose to all seven. `idx` says which teams are the seven. -/
noncomputable def padded (idx : V → Option (Fin 7))
    (hidx : ∀ a b i, idx a = some i → idx b = some i → a = b) : Meta V where
  beats a b := match idx a, idx b with
    | some i, some j => seven.beats i j
    | some _, none => true
    | none, some _ => false
    | none, none => decide (Fintype.equivFin V a < Fintype.equivFin V b)
  irrefl a := by cases h : idx a <;> simp [seven.irrefl]
  clear a b hab := by
    cases ha : idx a with
    | none =>
      cases hb : idx b with
      | none =>
        have : Fintype.equivFin V a ≠ Fintype.equivFin V b := fun h =>
          hab ((Fintype.equivFin V).injective h)
        rcases lt_or_gt_of_ne this with h | h <;> simp [h, h.le, not_lt.2 h.le]
      | some j => rfl
    | some i =>
      cases hb : idx b with
      | none => rfl
      | some j => exact seven.clear i j fun h => hab (hidx a b i ha (h ▸ hb))

theorem pokemonBoundReached : PokemonBoundReached := by
  intro k hk
  classical
  let W := {S : Finset (Fin 7 × Fin k) // #S = k}
  let main : Fin 7 → W := fun i => ⟨({i} : Finset (Fin 7)) ×ˢ univ, by simp⟩
  have hmem : ∀ (c : Fin 7 × Fin k) i, c ∈ (main i).1 ↔ c.1 = i := by
    intro c i; simp only [main, mem_product, mem_singleton, mem_univ, and_true]
  have hinj : Function.Injective main := by
    intro i j h
    have h1 : ((i, ⟨0, hk⟩) : Fin 7 × Fin k) ∈ (main j).1 := by rw [← h, hmem]
    exact (hmem _ _).1 h1
  let idx : W → Option (Fin 7) := fun T => if h : ∃ i, main i = T then some h.choose else none
  have hidxm : ∀ i, idx (main i) = some i := by
    intro i
    have h : ∃ j, main j = main i := ⟨i, rfl⟩
    simp only [idx, dite_eq_left h]
    exact congrArg some (hinj h.choose_spec)
  have hidx' : ∀ T i, idx T = some i → main i = T := by
    intro T i h
    by_cases hT : ∃ i, main i = T
    · simp only [idx, dite_eq_left hT, Option.some.injEq] at h
      rw [← h]; exact hT.choose_spec
    · simp [idx, hT] at h
  let M : Meta W := padded idx fun a b i ha hb => (hidx' a i ha).symm.trans (hidx' b i hb)
  have hmm : ∀ i j, M.score (main i) (main j) = seven.score i j := by
    intro i j; simp [score, M, padded, hidxm]
  have hmn : ∀ i T, idx T = none → M.score (main i) T = 1 := by
    intro i T hT; simp [score, M, padded, hidxm, hT]
  -- a mixture of main teams that is safe within `seven` is safe here
  have hsafe : ∀ (I : Finset (Fin 7)) (T : W), (∀ j, main j = T → 0 ≤ ∑ i ∈ I, seven.score i j) →
      0 ≤ ∑ S ∈ I.map ⟨main, hinj⟩, M.score S T := by
    intro I T h
    rw [sum_map]
    simp only [Function.Embedding.coeFn_mk]
    cases hT : idx T with
    | none => simp [hmn _ T hT]
    | some j =>
      have := hidx' T j hT
      subst this
      simp only [hmm]; exact h j rfl
  refine ⟨M, even ((univ : Finset (Fin 7)).map ⟨main, hinj⟩),
    even_optimal (by simp) (subset_univ _) fun T _ => hsafe _ T fun j _ => ?_, fun c => ?_,
    fun c _ => Or.inr ?_⟩
  · have : ∀ j, 0 ≤ ∑ i, seven.score i j := by decide
    exact this j
  · refine sum_pos' (fun T _ => ?_) ⟨main c.1, by simp [hmem], ?_⟩
    · unfold even; split_ifs <;> positivity
    · simp [even]
  · set I : Finset (Fin 7) := {j | seven.beats c.1 j} with hI
    have hI3 : ∀ i : Fin 7, #({j | seven.beats i j} : Finset (Fin 7)) = 3 := by decide
    have hIn : (I.map ⟨main, hinj⟩).Nonempty := by
      rw [map_nonempty, ← card_pos, hI, hI3]; norm_num
    refine ⟨even (I.map ⟨main, hinj⟩), even_optimal hIn ?_ ?_, ?_⟩
    · intro T hT
      obtain ⟨i, hi, rfl⟩ := mem_map.1 hT
      simp only [mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk, hmem]
      rintro rfl
      simp [hI, seven.irrefl] at hi
    · intro T hT
      refine hsafe _ T fun j hj => ?_
      subst hj
      have hne : c.1 ≠ j := by simpa [hmem] using hT
      have : ∀ i j : Fin 7, i ≠ j →
          0 ≤ ∑ l ∈ ({l | seven.beats i l} : Finset (Fin 7)), seven.score l j := by decide
      exact this c.1 j hne
    · have := supp_even hIn
      unfold supp at this
      rw [this, card_map, hI, hI3]

end MetaBan
