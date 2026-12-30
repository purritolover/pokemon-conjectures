import BanOrder.Tools

open Finset
namespace BanOrder

/-- The numbers in the construction, in units where `d = 2 * θ - 1`. -/
structure Par (θ : ℝ) (n N : ℕ) (d ε t : ℝ) : Prop where
  h : 1 / 2 < θ
  h1 : θ < 1
  hd : d = 2 * θ - 1
  n1 : (1 : ℝ) ≤ n
  hN0 : (0 : ℝ) < N
  hN1 : 2 * (n : ℝ) + 10 < N * (1 - θ)
  ε0 : 0 < ε
  ε1 : ε * n + ε * 10 ≤ d / 10
  ε2 : ε * n + ε * 10 ≤ (1 - θ) / 10
  t1 : n * (ε * t) = ε * n * (5 / 2) + ε * 2
  t2 : 5 / 2 * ε ≤ ε * t
  t3 : ε * t ≤ 9 / 2 * ε

noncomputable def cz (n : ℕ) (ε : ℝ) : ℝ := -(ε * n * (3 / 2) + ε / 4)
noncomputable def xa (ε : ℝ) : ℝ := ε / 4
noncomputable def xz (n : ℕ) (d ε t : ℝ) : ℝ := d + cz n ε + n * (d + ε * t)
noncomputable def xc (n : ℕ) (d ε : ℝ) : ℝ := (n + 2) * d + ε * n + ε * (13 / 4)
noncomputable def xb (n : ℕ) (d ε t : ℝ) (j : ℕ) : ℝ :=
  d + ε * (3 / 2) + j * d + j * ε - (ε * n - ε - j * ε) - ε * t

lemma exists_par {θ : ℝ} (h : 1 / 2 < θ) (h1 : θ < 1) {n : ℕ} (n1 : (1 : ℝ) ≤ n) :
    ∃ N ε t, Par θ n N (2 * θ - 1) ε t := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * (n : ℝ) + 10) / (1 - θ))
  have hN1 : 2 * (n : ℝ) + 10 < N * (1 - θ) := (div_lt_iff₀ (by linarith)).1 hN
  have hN0 : (0 : ℝ) < N := by by_contra hc; nlinarith
  have hn : (0 : ℝ) < 10 * (n + 10) := by linarith
  obtain ⟨d, hd⟩ : ∃ d, d = 2 * θ - 1 := ⟨_, rfl⟩
  have e0 : 0 < d * (1 - θ) / (10 * (n + 10)) :=
    div_pos (mul_pos (by linarith) (by linarith)) hn
  have e1 : d * (1 - θ) / (10 * (n + 10)) * n + d * (1 - θ) / (10 * (n + 10)) * 10
      = d * (1 - θ) / 10 := by field_simp
  have t0 : 0 < 2 / (n : ℝ) := by positivity
  have t2 : 2 / (n : ℝ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  refine ⟨N, d * (1 - θ) / (10 * (n + 10)), 5 / 2 + 2 / n, h, h1, rfl, n1, hN0, hN1, e0, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [e1]; nlinarith
  · rw [e1]; nlinarith
  · field_simp
  · nlinarith
  · nlinarith

variable {θ d ε t : ℝ} {n N : ℕ}

lemma Par.basic (P : Par θ n N d ε t) : 0 < d ∧ d < 1 ∧ ε ≤ ε * n ∧ 0 ≤ n * d ∧ n * d ≤ n :=
  ⟨by linarith [P.h, P.hd], by linarith [P.h1, P.hd], by nlinarith [P.ε0, P.n1],
    by nlinarith [P.h, P.hd, P.n1], by nlinarith [P.h1, P.hd, P.n1]⟩

lemma div_facts (P : Par θ n N d ε t) {x : ℝ} (h0 : 0 < x) (h1 : x ≤ N * (1 - θ)) :
    0 < x / N ∧ x / N ≤ 1 - θ ∧ N * (x / N) = x :=
  have := P.hN0
  ⟨div_pos h0 this, by rw [div_le_iff₀ this]; linarith, by field_simp⟩

lemma Par.a (P : Par θ n N d ε t) :
    0 < xa ε / N ∧ xa ε / N ≤ 1 - θ ∧ N * (xa ε / N) = xa ε := by
  have := P.basic; have := P.ε0; have := P.ε1; have := P.hN1; have := P.n1
  exact div_facts P (by unfold xa; linarith) (by unfold xa; linarith)

lemma Par.z (P : Par θ n N d ε t) :
    0 < xz n d ε t / N ∧ xz n d ε t / N ≤ 1 - θ ∧ N * (xz n d ε t / N) = xz n d ε t := by
  have := P.basic; have := P.ε0; have := P.ε1; have := P.hN1; have := P.n1; have := P.t1
  exact div_facts P (by unfold xz cz; linarith) (by unfold xz cz; linarith)

lemma Par.c (P : Par θ n N d ε t) :
    0 < xc n d ε / N ∧ xc n d ε / N ≤ 1 - θ ∧ N * (xc n d ε / N) = xc n d ε := by
  have := P.basic; have := P.ε0; have := P.ε1; have := P.hN1; have := P.n1
  exact div_facts P (by unfold xc; linarith) (by unfold xc; linarith)

lemma Par.b (P : Par θ n N d ε t) (j : Fin n) :
    0 < xb n d ε t j / N ∧ xb n d ε t j / N ≤ 1 - θ ∧
      N * (xb n d ε t j / N) = xb n d ε t j := by
  have := P.basic; have := P.ε0; have := P.ε1; have := P.hN1; have := P.n1
  have := P.t2; have := P.t3
  have j0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  have j1 : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.2
  have a1 : 0 ≤ (j : ℕ) * d := by nlinarith
  have a2 : ((j : ℕ) : ℝ) * d ≤ (j : ℕ) := by nlinarith
  have a3 : 0 ≤ (j : ℕ) * ε := by nlinarith
  have a4 : (j : ℕ) * ε + ε ≤ ε * n := by nlinarith
  exact div_facts P (by unfold xb; linarith) (by unfold xb; linarith)

/-- field, abusers in order, first ban, last abuser, culprit -/
abbrev Q (N n : ℕ) := Fin N ⊕ Fin n ⊕ Unit ⊕ Unit ⊕ Unit

open Classical in
noncomputable def qf (N n k : ℕ) (a z c : Prop) : Finset (Q N n) := univ.filter fun
  | .inl _ => True
  | .inr (.inl j) => k ≤ (j : ℕ)
  | .inr (.inr (.inl _)) => a
  | .inr (.inr (.inr (.inl _))) => z
  | .inr (.inr (.inr (.inr _))) => c

noncomputable def adv (n N : ℕ) (d ε t : ℝ) : Q N n → Q N n → ℝ
  | .inl _, .inl _ => -(d / 2)
  | .inl _, .inr (.inl j) => -d - xb n d ε t j / N
  | .inl _, .inr (.inr (.inl _)) => -d - xa ε / N
  | .inl _, .inr (.inr (.inr (.inl _))) => -d - xz n d ε t / N
  | .inl _, .inr (.inr (.inr (.inr _))) => -d - xc n d ε / N
  | .inr (.inl j), .inl _ => xb n d ε t j / N
  | .inr (.inl j), .inr (.inl i) => if i = j then -(d / 2) else if j < i then ε else -d - ε
  | .inr (.inl _), .inr (.inr (.inl _)) => -d - ε * (3 / 2)
  | .inr (.inl _), .inr (.inr (.inr (.inl _))) => ε * t
  | .inr (.inl _), .inr (.inr (.inr (.inr _))) => ε
  | .inr (.inr (.inl _)), .inl _ => xa ε / N
  | .inr (.inr (.inl _)), .inr (.inl _) => ε * (3 / 2)
  | .inr (.inr (.inl _)), .inr (.inr (.inl _)) => -(d / 2)
  | .inr (.inr (.inl _)), .inr (.inr (.inr (.inl _))) => cz n ε
  | .inr (.inr (.inl _)), .inr (.inr (.inr (.inr _))) => ε * 2
  | .inr (.inr (.inr (.inl _))), .inl _ => xz n d ε t / N
  | .inr (.inr (.inr (.inl _))), .inr (.inl _) => -d - ε * t
  | .inr (.inr (.inr (.inl _))), .inr (.inr (.inl _)) => -d - cz n ε
  | .inr (.inr (.inr (.inl _))), .inr (.inr (.inr (.inl _))) => -(d / 2)
  | .inr (.inr (.inr (.inl _))), .inr (.inr (.inr (.inr _))) => ε
  | .inr (.inr (.inr (.inr _))), .inl _ => xc n d ε / N
  | .inr (.inr (.inr (.inr _))), .inr (.inl _) => -d - ε
  | .inr (.inr (.inr (.inr _))), .inr (.inr (.inl _)) => -d - ε * 2
  | .inr (.inr (.inr (.inr _))), .inr (.inr (.inr (.inl _))) => -d - ε
  | .inr (.inr (.inr (.inr _))), .inr (.inr (.inr (.inr _))) => -(d / 2)

lemma adv0 (P : Par θ n N d ε t) (x y : Q N n) : 0 ≤ θ + adv n N d ε t x y := by
  have ⟨_, _, _, _, _⟩ := P.basic
  have := P.ε0; have := P.ε1; have := P.ε2; have := P.t2; have := P.t3; have := P.hd
  have := P.h; have := P.h1; have ⟨_, _, _⟩ := P.a; have ⟨_, _, _⟩ := P.z; have ⟨_, _, _⟩ := P.c
  rcases x with x | x | x | x | x <;> rcases y with y | y | y | y | y <;> simp only [adv, cz] <;>
    first
    | linarith
    | linarith [(P.b x).1]
    | linarith [(P.b y).2.1]
    | (split_ifs <;> linarith)

lemma adv1 (P : Par θ n N d ε t) (x y : Q N n) :
    adv n N d ε t x y + adv n N d ε t y x = 1 - 2 * θ := by
  have := P.hd
  rcases x with x | x | x | x | x <;> rcases y with y | y | y | y | y <;> simp only [adv] <;>
    first
    | linarith
    | (rcases lt_trichotomy x y with hh | hh | hh
       · rw [ite_eq_right hh.ne', ite_eq_left hh, ite_eq_right hh.ne, ite_eq_right hh.not_gt]; linarith
       · subst hh; simp; linarith
       · rw [ite_eq_right hh.ne, ite_eq_right hh.not_gt, ite_eq_right hh.ne', ite_eq_left hh]; linarith)

end BanOrder
