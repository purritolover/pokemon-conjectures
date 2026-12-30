import BanOrder.Basic

open Finset
namespace BanOrder
variable {V : Type} [Fintype V] [DecidableEq V]

/-- A metagame with equal usage, from the advantages `m x y = w x y - θ`. -/
def ofAdv (θ : ℝ) (m : V → V → ℝ) (h0 : ∀ x y, 0 ≤ θ + m x y)
    (h1 : ∀ x y, m x y + m y x = 1 - 2 * θ) : Meta V where
  w x y := θ + m x y
  use _ := 1
  nonneg := h0
  pair x y := by linarith [h1 x y]
  use_pos _ := one_pos

lemma str_adv (θ : ℝ) (m : V → V → ℝ) (h0) (h1) (L : Finset V) (x : V) :
    (ofAdv θ m h0 h1).str θ L x = ∑ y, if y ∈ L then (if y = x then 0 else m x y) else 0 := by
  rw [str_e, ← sum_filter, filter_mem_eq_inter, univ_inter]
  exact sum_congr rfl fun y _ => by simp [ofAdv, Meta.e]

/-- With equal usage, legal elements are ranked by total advantage. -/
lemma winRate_le (M : Meta V) (hu : ∀ x, M.use x = 1) (θ : ℝ) {L : Finset V} {x y : V}
    (hx : x ∈ L) (hy : y ∈ L) (h : M.str θ L y ≤ M.str θ L x) :
    M.winRate L y ≤ M.winRate L x := by
  rw [str_eq, str_eq] at h
  unfold Meta.winRate
  simp only [hu, one_mul, sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem hx,
    card_erase_of_mem hy] at h ⊢
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

lemma sum_other {n : ℕ} (j : Fin n) (r : ℝ) :
    (∑ i : Fin n, if i = j then 0 else r) = (n - 1) * r := by
  have : ∀ i : Fin n, (if i = j then 0 else r) = r - if i = j then r else 0 := by
    intro i; split_ifs <;> simp
  simp only [this, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

lemma sum_tail_range (n k j : ℕ) (hk : k ≤ j) (p q : ℝ) :
    (∑ i ∈ range (j + 1 + n), if k ≤ i then (if i = j then 0 else if j < i then p else q) else 0)
      = n * p + (j - k) * q := by
  induction n with
  | zero =>
    rw [add_zero, sum_range_succ, ite_eq_left hk, ite_eq_left rfl, add_zero]
    have : ∀ d, (∑ i ∈ range (k + d), if k ≤ i then q else 0) = d * q := by
      intro d
      induction d with
      | zero => 
        rw [add_zero, sum_eq_zero]; · simp
        intro i hi; rw [ite_eq_right]; have := mem_range.1 hi; omega
      | succ d ih => rw [← add_assoc, sum_range_succ, ih, ite_eq_left (by omega)]; push_cast; ring
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h2 := this d
    rw [← h2.trans (by push_cast; ring :
      (d : ℝ) * q = ((0:ℕ) : ℝ) * p + (((k + d : ℕ) : ℝ) - k) * q)]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [ite_eq_right (by omega : ¬ i = k + d), ite_eq_right (by omega : ¬ k + d < i)]
  | succ n ih =>
    rw [← add_assoc, sum_range_succ, ih, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    push_cast; ring

lemma sum_tail {n : ℕ} (k : ℕ) (j : Fin n) (hk : k ≤ j) (p q : ℝ) :
    (∑ i : Fin n, if k ≤ (i : ℕ) then (if i = j then 0 else if j < i then p else q) else 0)
      = (n - 1 - j) * p + (j - k) * q := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt j.2)
  have h := sum_tail_range d k j hk p q
  have e : (j : ℕ) + 1 + d = n := by omega
  rw [e, ← Fin.sum_univ_eq_sum_range
    (fun i => if k ≤ i then (if i = (j:ℕ) then 0 else if (j:ℕ) < i then p else q) else 0) n] at h
  have e' : (d : ℝ) = n - 1 - j := by
    have : ((j : ℕ) : ℝ) + 1 + d = n := by exact_mod_cast e
    linarith
  rw [← e', ← h]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fin.ext_iff, Fin.lt_def]

lemma sum_ge {n : ℕ} (k : ℕ) (hk : k ≤ n) (r : ℝ) :
    (∑ i : Fin n, if k ≤ (i : ℕ) then r else 0) = (n - k) * r := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if k ≤ i then r else 0) n]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero =>
    rw [add_zero, sum_eq_zero]; · simp
    intro i hi; rw [ite_eq_right]; have := mem_range.1 hi; omega
  | succ d ih => rw [← add_assoc, sum_range_succ, ih, ite_eq_left (by omega)]; push_cast; ring

end BanOrder
