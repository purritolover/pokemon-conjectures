import MetaBan.Balanced

open Finset

set_option linter.unusedSectionVars false

namespace MetaBan
variable {V : Type} [Fintype V] [DecidableEq V] {M : Meta V}

namespace Meta

theorem flip {a b : V} (h : a ≠ b) (hn : ¬ M.beats a b = true) : M.beats b a = true := by
  have := M.clear a b h
  cases hb : M.beats b a <;> simp_all

theorem asymm {a b : V} (h : M.beats a b = true) : ¬ M.beats b a = true := by
  intro h'
  by_cases hab : a = b
  · subst hab; simp [M.irrefl] at h
  · have := M.clear a b hab; simp [h, h'] at this

theorem ne_of_beats {a b : V} (h : M.beats a b = true) : a ≠ b := by
  rintro rfl; simp [M.irrefl] at h

/-- In a balanced metagame with common-victim number 1, a cycle `a, b, c` of victims of `v`
gives the team `z` beaten by `a` and `b`. -/
theorem third_team (hcom : ∀ a b, a ≠ b → #{c | M.beats a c ∧ M.beats b c} = 1) {v a b c : V}
    (hout : ∀ x, M.beats v x = true ↔ x = a ∨ x = b ∨ x = c) (hab : M.beats a b = true) :
    ∃ z, M.beats a z = true ∧ M.beats b z = true ∧ M.beats z c = true ∧ M.beats z v = true := by
  have hva : M.beats v a = true := (hout a).2 (by simp)
  have hvb : M.beats v b = true := (hout b).2 (by simp)
  obtain ⟨z, hz⟩ := card_eq_one.1 (hcom a b (ne_of_beats hab))
  have hz' : z ∈ ({c | M.beats a c ∧ M.beats b c} : Finset V) := by rw [hz]; simp
  simp only [mem_filter, mem_univ, true_and] at hz'
  obtain ⟨haz, hbz⟩ := hz'
  have hvz : v ≠ z := by rintro rfl; exact asymm hva haz
  have hzv : M.beats z v = true := by
    refine flip hvz fun h => ?_
    obtain ⟨m, hm⟩ := card_eq_one.1 (hcom v a (ne_of_beats hva))
    have h1 : z ∈ ({c | M.beats v c ∧ M.beats a c} : Finset V) := by simp [h, haz]
    have h2 : b ∈ ({c | M.beats v c ∧ M.beats a c} : Finset V) := by simp [hvb, hab]
    rw [hm, mem_singleton] at h1 h2
    exact ne_of_beats hbz (h2.trans h1.symm)
  refine ⟨z, haz, hbz, ?_, hzv⟩
  obtain ⟨m, hm⟩ := card_eq_one.1 (hcom v z hvz)
  have hm' : m ∈ ({c | M.beats v c ∧ M.beats z c} : Finset V) := by rw [hm]; simp
  simp only [mem_filter, mem_univ, true_and] at hm'
  rcases (hout m).1 hm'.1 with rfl | rfl | rfl
  · exact absurd hm'.2 (asymm haz)
  · exact absurd hm'.2 (asymm hbz)
  · exact hm'.2

theorem last_arc (hdeg : ∀ a, #{b | M.beats a b} = 3)
    (hcom : ∀ a b, a ≠ b → #{c | M.beats a c ∧ M.beats b c} = 1) {a b y z : V}
    (hab : M.beats a b = true) (hay : M.beats a y = true) (haz : M.beats a z = true)
    (hyb : M.beats y b = true) (hbz : M.beats b z = true) (hyz : y ≠ z) :
    M.beats z y = true := by
  have hout : ({x | M.beats a x} : Finset V) = {b, y, z} := by
    symm
    apply eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [hab, hay, haz]
    · rw [hdeg, card_eq_three.2 ⟨b, y, z, (ne_of_beats hyb).symm, ne_of_beats hbz, hyz, rfl⟩]
  obtain ⟨m, hm⟩ := card_eq_one.1 (hcom a z (ne_of_beats haz))
  have hm' : m ∈ ({c | M.beats a c ∧ M.beats z c} : Finset V) := by rw [hm]; simp
  simp only [mem_filter, mem_univ, true_and] at hm'
  have h1 : m ∈ ({b, y, z} : Finset V) := by rw [← hout]; simp [hm'.1]
  simp only [mem_insert, mem_singleton] at h1
  rcases h1 with rfl | rfl | rfl
  · exact absurd hm'.2 (asymm hbz)
  · exact hm'.2
  · exact absurd rfl (ne_of_beats hm'.2)

theorem same_seven [Nonempty V] (hcard : Fintype.card V = 7) (hdeg : ∀ a, #{b | M.beats a b} = 3)
    (hcom : ∀ a b, a ≠ b → #{c | M.beats a c ∧ M.beats b c} = 1) : Same M seven := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have ex : ∀ u w, u ≠ w → ∃ x, M.beats u x = true ∧ M.beats w x = true := by
    intro u w h
    obtain ⟨x, hx⟩ := card_pos.1 (by rw [hcom u w h]; exact one_pos)
    exact ⟨x, by simpa using hx⟩
  obtain ⟨a, ha⟩ := card_pos.1 (by rw [hdeg v]; norm_num : 0 < #{b | M.beats v b})
  have hva : M.beats v a = true := by simpa using ha
  obtain ⟨b, hvb, hab⟩ := ex v a (ne_of_beats hva)
  obtain ⟨c, hvc, hbc⟩ := ex v b (ne_of_beats hvb)
  have hac : a ≠ c := by rintro rfl; exact asymm hab hbc
  have hca : M.beats c a = true := by
    refine flip hac fun h => ?_
    obtain ⟨m, hm⟩ := card_eq_one.1 (hcom v a (ne_of_beats hva))
    have h1 : b ∈ ({c | M.beats v c ∧ M.beats a c} : Finset V) := by simp [hvb, hab]
    have h2 : c ∈ ({c | M.beats v c ∧ M.beats a c} : Finset V) := by simp [hvc, h]
    rw [hm, mem_singleton] at h1 h2
    exact ne_of_beats hbc (h1.trans h2.symm)
  have hset : ({x | M.beats v x} : Finset V) = {a, b, c} := by
    symm
    apply eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [hva, hvb, hvc]
    · rw [hdeg, card_eq_three.2 ⟨a, b, c, ne_of_beats hab, hac, ne_of_beats hbc, rfl⟩]
  have hout : ∀ x, M.beats v x = true ↔ x = a ∨ x = b ∨ x = c := by
    intro x
    have : x ∈ ({x | M.beats v x} : Finset V) ↔ x ∈ ({a, b, c} : Finset V) := by rw [hset]
    simpa using this
  obtain ⟨z, haz, hbz, hzc, hzv⟩ := third_team hcom hout hab
  obtain ⟨x, hbx, hcx, hxa, hxv⟩ :=
    third_team hcom (a := b) (b := c) (c := a) (fun x => by rw [hout]; tauto) hbc
  obtain ⟨y, hcy, hay, hyb, hyv⟩ :=
    third_team hcom (a := c) (b := a) (c := b) (fun x => by rw [hout]; tauto) hca
  have hyz : y ≠ z := by rintro rfl; exact asymm hbz hyb
  have hzx : z ≠ x := by rintro rfl; exact asymm hcx hzc
  have hxy : x ≠ y := by rintro rfl; exact asymm hay hxa
  have hzy := last_arc hdeg hcom hab hay haz hyb hbz hyz
  have hxz := last_arc hdeg hcom hbc hbz hbx hzc hcx hzx
  have hyx := last_arc hdeg hcom hca hcx hcy hxa hay hxy
  let f : Fin 7 → V := ![v, a, b, z, c, y, x]
  have hf : ∀ i j, seven.beats i j = true → M.beats (f i) (f j) = true := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first
      | exact absurd h (by decide)
      | assumption
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    by_cases h : seven.beats i j = true
    · exact ne_of_beats (hf i j h) hij
    · exact ne_of_beats (hf j i (flip hne h)) hij.symm
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by simp [hcard]⟩
  refine ⟨(Equiv.ofBijective f hbij).symm, fun u w => ?_⟩
  obtain ⟨i, rfl⟩ := hbij.2 u
  obtain ⟨j, rfl⟩ := hbij.2 w
  have hs : ∀ i, (Equiv.ofBijective f hbij).symm (f i) = i := fun i =>
    (Equiv.ofBijective f hbij).symm_apply_apply i
  rw [hs, hs]
  by_cases hij : i = j
  · subst hij; rw [M.irrefl, seven.irrefl]
  · cases h : seven.beats i j
    · have := hf j i (flip hij (by simp [h]))
      simpa using asymm this
    · exact hf i j h

/-- The seven-team example is balanced. -/
theorem seven_balanced {V : Type} [Fintype V] [DecidableEq V] {M : Meta V} (h : Same M seven) :
    (∀ a, #{b | M.beats a b} = 2 * 1 + 1) ∧
      ∀ a b, a ≠ b → #{c | M.beats a c ∧ M.beats b c} = 1 := by
  obtain ⟨e, he⟩ := h
  have h1 : ∀ i, #{j | seven.beats i j} = 3 := by decide
  have h2 : ∀ i j, i ≠ j → #{k | seven.beats i k ∧ seven.beats j k} = 1 := by decide
  constructor
  · intro a
    refine Eq.trans ?_ (h1 (e a))
    exact card_equiv e (by intro b; simp [he])
  · intro a b hab
    rw [← h2 (e a) (e b) (fun h => hab (e.injective h))]
    exact card_equiv e (by intro c; simp [he])

end Meta
end MetaBan
