import Retest.Cap

open Finset
namespace Retest
variable {V : Type} [Fintype V]

open Classical in
theorem answerExists : AnswerExists := by
  intro V _ _ _ M T u hu hu1 H
  let v : V → ℝ := fun j => if j ∈ T then 1 - u else -u
  let K : Set (V → ℝ) := stdSimplex ℝ V
  have kK : IsCompact K := isCompact_stdSimplex ℝ V
  have cK : Convex ℝ K := convex_stdSimplex ℝ V
  have mixK : ∀ p, p ∈ K ↔ IsMix p := fun p => Iff.rfl
  have pure_mem : ∀ j : V, (Pi.single j 1 : V → ℝ) ∈ K := fun j => single_mem_stdSimplex ℝ j
  have neK : K.Nonempty := ⟨_, pure_mem (Classical.arbitrary V)⟩
  -- the best win rate, above one half, of a single team against `p`
  let loss : (V → ℝ) → ℝ := fun p => univ.sup' univ_nonempty fun i => ∑ j, p j * (M.w i j - 1 / 2)
  have closs : Continuous loss := by
    refine Continuous.finset_sup'_apply _ fun i _ => ?_
    fun_prop
  have gap (p) (hp : p ∈ K) (i : V) :
      ∑ j, p j * (M.w i j - 1 / 2) = 1 / 2 - M.rate p i := by
    have : ∀ j, p j * (M.w i j - 1 / 2) = p j * (1 / 2) - p j * M.w j i := by
      intro j; have := M.pair i j; linear_combination p j * this
    simp only [this, sum_sub_distrib, ← sum_mul, ((mixK p).1 hp).2, Meta.rate, one_mul]
  have loss0 : ∀ p ∈ K, 0 ≤ loss p := by
    intro p hp
    by_contra hc
    have hc' : ∀ i, 1 / 2 < M.rate p i := by
      intro i
      have := (le_sup' (fun i => ∑ j, p j * (M.w i j - 1 / 2)) (mem_univ i)).trans_lt
        (not_le.1 hc)
      simp only [gap p hp i] at this; linarith
    have h1 := rate_swap M ((mixK p).1 hp) ((mixK p).1 hp)
    obtain ⟨i, hi⟩ : ∃ i, 0 < p i := by
      by_contra hn
      push Not at hn
      have := sum_nonpos fun i (_ : i ∈ univ) => hn i
      rw [((mixK p).1 hp).2] at this; linarith
    have h2 : ∑ j, p j * (1 / 2) < ∑ j, p j * M.rate p j :=
      sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hc' j).le (hp.1 j))
        ⟨i, mem_univ i, mul_lt_mul_of_pos_left (hc' i) hi⟩
    rw [← sum_mul, ((mixK p).1 hp).2] at h2
    linarith
  -- a small slope that keeps every mix beatable
  obtain ⟨s, s0, hs⟩ : ∃ s : ℝ, 0 < s ∧ ∀ p ∈ K, s * ∑ j, p j * v j ≤ loss p := by
    let K' : Set (V → ℝ) := K ∩ {p | 0 ≤ ∑ j, p j * v j}
    have kK' : IsCompact K' := kK.inter_right (isClosed_le continuous_const (by fun_prop))
    have vle : ∀ p ∈ K, ∑ j, p j * v j ≤ 1 := by
      intro p hp
      rw [← ((mixK p).1 hp).2]
      refine sum_le_sum fun j _ => mul_le_of_le_one_right (hp.1 j) ?_
      simp only [v]; split_ifs <;> linarith
    rcases K'.eq_empty_or_nonempty with h0 | h0
    · refine ⟨1, one_pos, fun p hp => ?_⟩
      have : ¬ 0 ≤ ∑ j, p j * v j := fun h => by
        have : p ∈ K' := ⟨hp, h⟩
        simp [h0] at this
      linarith [loss0 p hp]
    · obtain ⟨q, hq, hmin⟩ := kK'.exists_isMinOn h0 closs.continuousOn
      have hq0 : 0 < loss q := by
        refine lt_of_le_of_ne (loss0 q hq.1) fun h => ?_
        have hset : M.Settled univ q := by
          refine ⟨(mixK q).1 hq.1, by simp, fun i _ => ?_⟩
          have := le_sup' (fun i => ∑ j, q j * (M.w i j - 1 / 2)) (mem_univ i)
          simp only [gap q hq.1 i] at this
          have h' : loss q = univ.sup' univ_nonempty fun i => ∑ j, q j * (M.w i j - 1 / 2) := rfl
          simp only [fun i => gap q hq.1 i] at h'
          linarith
        have h1 := H q hset
        have h2 : ∑ j, q j * v j = (∑ i ∈ T, q i) - u := by
          have : ∀ j, q j * v j = (if j ∈ T then q j else 0) - q j * u := by
            intro j; simp only [v]; split_ifs <;> ring
          simp only [this, sum_sub_distrib, ← sum_mul, ((mixK q).1 hq.1).2, sum_ite_mem,
            univ_inter, one_mul]
        have h3 : 0 ≤ ∑ j, q j * v j := hq.2
        linarith
      refine ⟨loss q, hq0, fun p hp => ?_⟩
      by_cases h : 0 ≤ ∑ j, p j * v j
      · have := isMinOn_iff.1 hmin p ⟨hp, h⟩
        nlinarith [vle p hp]
      · nlinarith [loss0 p hp]
  -- minimax
  let f : (V → ℝ) → (V → ℝ) → ℝ := fun p y =>
    ∑ i, y i * ∑ j, p j * (M.w i j - 1 / 2 - s * v j)
  have fl (p) : IsLinearMap ℝ (f p) :=
    ⟨fun a b => by simp [f, add_mul, sum_add_distrib], fun r a => by simp [f, mul_sum, mul_assoc]⟩
  have fr (y) : IsLinearMap ℝ (fun p => f p y) :=
    ⟨fun a b => by simp [f, add_mul, sum_add_distrib, mul_add],
     fun r a => by
      simp only [f, Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Sion.exists_isSaddlePointOn' (X := K) (Y := K) (f := f)
    (ne_X := neK) (kX := kK) (cX := cK) (ne_Y := neK) (kY := kK) (cY := cK)
    (hfy := fun y _ => (by fun_prop : Continuous fun p => f p y).lowerSemicontinuous.lowerSemicontinuousOn _)
    (hfy' := fun y _ => (((fr y).mk' _).convexOn cK).quasiconvexOn)
    (hfx := fun p _ => (by fun_prop : Continuous fun y => f p y).upperSemicontinuous.upperSemicontinuousOn _)
    (hfx' := fun p _ => (((fl p).mk' _).concaveOn cK).quasiconcaveOn)
  have hval : ∀ j, 0 ≤ f (Pi.single j 1) b := by
    intro j
    obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' univ_nonempty
      (fun i => ∑ j, a j * (M.w i j - 1 / 2))
    have h1 : f a (Pi.single i 1) ≤ f (Pi.single j 1) b := hab _ (pure_mem j) _ (pure_mem i)
    refine le_trans ?_ h1
    have h2 := hs a ha
    have h3 : loss a = ∑ j, a j * (M.w i j - 1 / 2) := hi
    have h4 : f a (Pi.single i 1)
        = ∑ j, a j * (M.w i j - 1 / 2) - s * ∑ j, a j * v j := by
      have h5 : f a (Pi.single i 1) = ∑ j, a j * (M.w i j - 1 / 2 - s * v j) := by
        simp only [f, Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
      rw [h5, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [h4]; linarith
  have hval' : ∀ j, 1 / 2 + s * v j ≤ M.rate b j := by
    intro j
    have h1 : f (Pi.single j 1) b = M.rate b j - (1 / 2 + s * v j) := by
      simp only [f, Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
        Meta.rate]
      have : ∀ i, b i * (M.w i j - 1 / 2 - s * v j) = b i * M.w i j - b i * (1 / 2 + s * v j) := by
        intro i; ring
      simp only [this, sum_sub_distrib, ← sum_mul, ((mixK b).1 hb).2, one_mul]
    linarith [hval j]
  refine ⟨b, s * (1 - u), s * u, by nlinarith, by positivity, ⟨(mixK b).1 hb, ?_, ?_⟩, ?_⟩
  · intro j hj; have := hval' j; simpa [v, hj] using this
  · intro j hj; have := hval' j; simp only [v, hj, ite_false] at this; linarith
  · rw [show s * u + s * (1 - u) = s by ring, mul_div_cancel_left₀ _ s0.ne']

end Retest
