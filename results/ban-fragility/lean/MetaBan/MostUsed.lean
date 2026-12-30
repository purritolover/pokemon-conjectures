import MetaBan.Pokemon

open Finset

set_option linter.unusedSectionVars false

namespace MetaBan
namespace Meta

/-! ## A cycle of `2 * m + 1` teams -/

theorem val_neg_add {m : ℕ} {d : ZMod (2 * m + 1)} (h : d ≠ 0) : (-d).val + d.val = 2 * m + 1 := by
  haveI : NeZero d := ⟨h⟩
  rw [ZMod.val_neg_of_ne_zero]
  have := d.val_lt
  omega

/-- Is `d` one of `1, ..., m` modulo `2 * m + 1`? -/
def ahead (m : ℕ) (d : ZMod (2 * m + 1)) : Bool := decide (1 ≤ d.val ∧ d.val ≤ m)

theorem ahead_zero (m : ℕ) : ahead m 0 = false := by simp [ahead]

theorem ahead_neg {m : ℕ} {d : ZMod (2 * m + 1)} (h : d ≠ 0) : ahead m d = !ahead m (-d) := by
  have h1 := val_neg_add h
  have h2 : d.val ≠ 0 := fun h' => h ((ZMod.val_eq_zero d).1 h')
  by_cases h3 : d.val ≤ m
  · have : ¬ (-d).val ≤ m := by omega
    simp [ahead, h3, this]; omega
  · have h4 : (-d).val ≤ m := by omega
    have h5 : 1 ≤ (-d).val := by have := d.val_lt; omega
    simp [ahead, h3, h4]; omega

/-- Teams `u = inl 0` and `v = inl 1`, and a cycle `R`: `v` beats `u`, `u` beats `R`,
`R` beats `v`. -/
def hub (m : ℕ) : Meta (Fin 2 ⊕ ZMod (2 * m + 1)) where
  beats a b := match a, b with
    | .inl i, .inl j => decide (i = 1 ∧ j = 0)
    | .inl i, .inr _ => decide (i = 0)
    | .inr _, .inl j => decide (j = 1)
    | .inr i, .inr j => ahead m (j - i)
  irrefl a := by
    rcases a with i | i
    · fin_cases i <;> rfl
    · simp [ahead_zero]
  clear a b hab := by
    rcases a with i | i <;> rcases b with j | j
    · fin_cases i <;> fin_cases j <;> simp_all
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
    · have : j - i ≠ 0 := fun h => hab (by rw [sub_eq_zero.1 h])
      simpa using ahead_neg this

theorem cycle_sum (m : ℕ) (j : ZMod (2 * m + 1)) :
    ∑ i, (hub m).score (.inr i) (.inr j) = 0 := by
  have h : ∑ i, (hub m).score (.inr i) (.inr j) = - ∑ i, (hub m).score (.inr i) (.inr j) := by
    conv_lhs => rw [← (Equiv.subLeft (j + j)).sum_comp]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h1 : j - (j + j - i) = i - j := by ring
    have h2 : j + j - i - j = j - i := by ring
    simp [score, hub, h1, h2]
  linarith

theorem cycle_sum_real (m : ℕ) (j : ZMod (2 * m + 1)) (c : ℝ) :
    ∑ i, c * ((hub m).score (.inr i) (.inr j) : ℝ) = 0 := by
  rw [← mul_sum]
  have := cycle_sum m j
  have h : ((∑ i, (hub m).score (.inr i) (.inr j) : ℤ) : ℝ) = 0 := by rw [this]; simp
  push_cast at h
  rw [h, mul_zero]

theorem s_uv (m : ℕ) : (hub m).score (.inl 0) (.inl 1) = -1 := by simp [score, hub]
theorem s_vu (m : ℕ) : (hub m).score (.inl 1) (.inl 0) = 1 := by simp [score, hub]
theorem s_uR (m : ℕ) (r) : (hub m).score (.inl 0) (.inr r) = 1 := by simp [score, hub]
theorem s_vR (m : ℕ) (r) : (hub m).score (.inl 1) (.inr r) = -1 := by simp [score, hub]
theorem s_Ru (m : ℕ) (r) : (hub m).score (.inr r) (.inl 0) = -1 := by simp [score, hub]
theorem s_Rv (m : ℕ) (r) : (hub m).score (.inr r) (.inl 1) = 1 := by simp [score, hub]

/-- A third on `u`, a third on `v`, a third spread evenly over `R`. -/
noncomputable def hubX (m : ℕ) : Fin 2 ⊕ ZMod (2 * m + 1) → ℝ :=
  Sum.elim (fun _ => 1 / 3) fun _ => 1 / 3 / (2 * m + 1)

noncomputable def hubR (m : ℕ) : Fin 2 ⊕ ZMod (2 * m + 1) → ℝ :=
  Sum.elim (fun _ => 0) fun _ => 1 / (2 * m + 1)

noncomputable def hubU (m : ℕ) : Fin 2 ⊕ ZMod (2 * m + 1) → ℝ :=
  Sum.elim (fun i => if i = 0 then 1 else 0) fun _ => 0

theorem hub_optimal (m : ℕ) : (hub m).IsOptimal univ (hubX m) := by
  have hm : (2 * m + 1 : ℝ) ≠ 0 := by positivity
  refine ⟨fun a => ?_, by simp, ?_, fun b _ => le_of_eq ?_⟩
  · rcases a with a | a <;> simp only [hubX, Sum.elim_inl, Sum.elim_inr] <;> positivity
  · simp [hubX, Fintype.sum_sum_type, ZMod.card]; field_simp; norm_num
  · rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [hubX, Sum.elim_inl, Sum.elim_inr]
    rcases b with b | b
    · fin_cases b
      · simp [score_self, s_vu, s_Ru, ZMod.card]; field_simp; norm_num
      · simp [score_self, s_uv, s_Rv, ZMod.card]; field_simp; norm_num
    · rw [cycle_sum_real, s_uR, s_vR]; norm_num

theorem hub_ban_v (m : ℕ) : (hub m).IsOptimal (univ.erase (.inl 1)) (hubU m) := by
  refine ⟨fun a => ?_, fun a ha => ?_, ?_, fun b hb => ?_⟩
  · rcases a with a | a <;> simp only [hubU, Sum.elim_inl, Sum.elim_inr]
    · split_ifs <;> norm_num
    · exact le_rfl
  · have : a = .inl 1 := by simpa using ha
    subst this; simp [hubU]
  · simp [hubU, Fintype.sum_sum_type]
  · rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [hubU, Sum.elim_inl, Sum.elim_inr]
    rcases b with b | b
    · fin_cases b
      · simp [score_self]
      · simp at hb
    · simp [s_uR]

theorem hub_ban_u (m : ℕ) : (hub m).IsOptimal (univ.erase (.inl 0)) (hubR m) := by
  have hm : (2 * m + 1 : ℝ) ≠ 0 := by positivity
  refine ⟨fun a => ?_, fun a ha => ?_, ?_, fun b hb => ?_⟩
  · rcases a with a | a <;> simp only [hubR, Sum.elim_inl, Sum.elim_inr] <;> positivity
  · have : a = .inl 0 := by simpa using ha
    subst this; simp [hubR]
  · simp [hubR, Fintype.sum_sum_type, ZMod.card, hm]
  · rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [hubR, Sum.elim_inl, Sum.elim_inr]
    rcases b with b | b
    · fin_cases b
      · simp at hb
      · simp [s_Rv, ZMod.card, hm]
    · rw [cycle_sum_real]; simp

/-! ## From a pattern to a metagame where every choice of `k` Pokémon is legal -/

/-- The pattern `N`, with extra teams that lose to all teams of the pattern. -/
noncomputable def pad {W I : Type} [Fintype W] [DecidableEq W] [DecidableEq I] (N : Meta I)
    (idx : W → Option I) (hidx : ∀ a b i, idx a = some i → idx b = some i → a = b) : Meta W where
  beats a b := match idx a, idx b with
    | some i, some j => N.beats i j
    | some _, none => true
    | none, some _ => false
    | none, none => decide (Fintype.equivFin W a < Fintype.equivFin W b)
  irrefl a := by cases h : idx a <;> simp [N.irrefl]
  clear a b hab := by
    cases ha : idx a with
    | none =>
      cases hb : idx b with
      | none =>
        have : Fintype.equivFin W a ≠ Fintype.equivFin W b := fun h =>
          hab ((Fintype.equivFin W).injective h)
        rcases lt_or_gt_of_ne this with h | h <;> simp [h, h.le, not_lt.2 h.le]
      | some j => rfl
    | some i =>
      cases hb : idx b with
      | none => rfl
      | some j => exact N.clear i j fun h => hab (hidx a b i ha (h ▸ hb))

/-- Any pattern `N` can be realized with teams of `k` Pokémon that share no Pokémon. -/
theorem realize {I : Type} [Fintype I] [DecidableEq I] (N : Meta I) (k : ℕ) (hk : 0 < k) :
    ∃ (M : Meta {S : Finset (I × Fin k) // #S = k})
      (push : (I → ℝ) → {S : Finset (I × Fin k) // #S = k} → ℝ),
      (∀ p, N.IsOptimal univ p → M.IsOptimal univ (push p)) ∧
      (∀ (c : I × Fin k) p, N.IsOptimal (univ.erase c.1) p →
        M.IsOptimal {T | c ∉ T.1} (push p)) ∧
      (∀ p c, usage (fun T => T.1) (push p) c = p c.1) ∧
      ∀ p, #{T | push p T ≠ 0} = #{i | p i ≠ 0} := by
  classical
  let W := {S : Finset (I × Fin k) // #S = k}
  let main : I → W := fun i => ⟨({i} : Finset I) ×ˢ univ, by simp⟩
  have hmem : ∀ (c : I × Fin k) i, c ∈ (main i).1 ↔ c.1 = i := by
    intro c i; simp only [main, mem_product, mem_singleton, mem_univ, and_true]
  have hinj : Function.Injective main := by
    intro i j h
    have h1 : ((i, ⟨0, hk⟩) : I × Fin k) ∈ (main j).1 := by rw [← h, hmem]
    exact (hmem _ _).1 h1
  let idx : W → Option I := fun T => if h : ∃ i, main i = T then some h.choose else none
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
  let M : Meta W := pad N idx fun a b i ha hb => (hidx' a i ha).symm.trans (hidx' b i hb)
  have hmm : ∀ i j, M.score (main i) (main j) = N.score i j := by
    intro i j; simp [score, M, pad, hidxm]
  have hmn : ∀ i T, idx T = none → M.score (main i) T = 1 := by
    intro i T hT; simp [score, M, pad, hidxm, hT]
  let push : (I → ℝ) → W → ℝ := fun p T => (idx T).elim 0 p
  have hpm : ∀ p i, push p (main i) = p i := by intro p i; simp [push, hidxm]
  have hsum : ∀ p (f : W → ℝ), ∑ T, push p T * f T = ∑ i, p i * f (main i) := by
    intro p f
    rw [← sum_subset (subset_univ (univ.map ⟨main, hinj⟩)), sum_map]
    · simp [hpm]
    · intro T _ hT
      cases h : idx T with
      | none => simp [push, h]
      | some i => exact absurd (mem_map.2 ⟨i, mem_univ i, hidx' T i h⟩) hT
  have hopt : ∀ p (A : Finset I) (B : Finset W), N.IsOptimal A p → (∀ i, main i ∈ B ↔ i ∈ A) →
      M.IsOptimal B (push p) := by
    intro p A B hp hAB
    refine ⟨fun T => ?_, fun T hT => ?_, ?_, fun T hT => ?_⟩
    · cases h : idx T with
      | none => simp [push, h]
      | some i => simpa [push, h] using hp.nonneg i
    · cases h : idx T with
      | none => simp [push, h]
      | some i =>
        have := hidx' T i h
        subst this
        rw [hpm]; exact hp.allowed i fun h => hT ((hAB i).2 h)
    · have := hsum p fun _ => 1
      simpa [hp.total] using this
    · rw [hsum p fun S => (M.score S T : ℝ)]
      cases h : idx T with
      | none => simp [hmn _ T h, hp.total]
      | some i =>
        have := hidx' T i h
        subst this
        simp only [hmm]; exact hp.safe i ((hAB i).1 hT)
  refine ⟨M, push, fun p hp => hopt p _ _ hp (by simp), fun c p hp => hopt p _ _ hp ?_, ?_, ?_⟩
  · intro i
    simp only [mem_filter, mem_univ, true_and, hmem, mem_erase, and_true]
    exact ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩
  · intro p c
    have := hsum p fun T => if c ∈ T.1 then 1 else 0
    simp only [mul_ite, mul_one, mul_zero, hmem, sum_ite_eq, mem_univ, if_true] at this
    rw [← this, usage, sum_filter]
  · intro p
    rw [← card_map ⟨main, hinj⟩]
    congr 1
    ext T
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hT
      cases h : idx T with
      | none => simp [push, h] at hT
      | some i => exact ⟨i, by simpa [push, h] using hT, hidx' T i h⟩
    · rintro ⟨i, hi, rfl⟩
      rwa [hpm]

end Meta

open Meta

theorem mostUsedNoLimit : MostUsedNoLimit := by
  intro k m hk
  obtain ⟨M, push, h1, h2, h3, h4⟩ := realize (hub m) k hk
  have hm : (0 : ℝ) < 2 * m + 1 := by positivity
  have hle : ∀ a, hubX m a ≤ 1 / 3 := by
    rintro (a | a)
    · exact le_rfl
    · simp only [hubX, Sum.elim_inr]
      exact div_le_self (by norm_num) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  refine ⟨_, inferInstance, inferInstance, M, push (hubX m), (.inl 1, ⟨0, hk⟩), (.inl 0, ⟨0, hk⟩),
    ?_, h1 _ (hub_optimal m), fun e => ?_, fun e => ?_, fun e => ?_,
    ⟨_, h2 _ _ (hub_ban_v m), ?_⟩, ⟨_, h2 _ _ (hub_ban_u m), ?_⟩⟩
  · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, ZMod.card]; ring
  · rw [h3]; rcases e.1 with a | a <;> simp only [hubX, Sum.elim_inl, Sum.elim_inr] <;> positivity
  · rw [h3, h3]; exact hle _
  · rw [h3, h3]; exact hle _
  · rw [h4]
    have : ({a | hubU m a ≠ 0} : Finset (Fin 2 ⊕ ZMod (2 * m + 1))) = {.inl 0} := by
      ext a
      rw [mem_filter, mem_singleton]
      rcases a with a | a <;> simp [hubU]
    rw [this, card_singleton]
  · rw [h4]
    have : ({a | hubR m a ≠ 0} : Finset (Fin 2 ⊕ ZMod (2 * m + 1)))
        = univ.map Function.Embedding.inr := by
      ext a; rcases a with a | a <;> simp [hubR, hm.ne']
    rw [this, card_map, card_univ, ZMod.card]

end MetaBan
