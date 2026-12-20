import Range.ANearGrouped

/-! The domain of a unit translation is detected by the upper endpoint
distance. One extra prefix level suffices to transport all endpoint and
residue tests in either direction. -/
namespace HTRange.A

variable {p B k : ℕ} {a b : Addr p}

def dec (a : Addr p) (i : Fin p) : Addr p :=
  (a.1, Function.update a.2 i (a.2 i - 1))

theorem dec_inc (a : Addr p) (i : Fin p) : dec (inc a i) i = a := by
  refine Prod.ext ?_ ?_
  · rfl
  simp [dec,inc]

theorem inc_dec (a : Addr p) (i : Fin p) (hi : 0 < a.2 i) :
    inc (dec a i) i = a := by
  refine Prod.ext ?_ ?_
  · rfl
  funext j
  by_cases he : j = i
  · subst j
    simp [dec,inc,Nat.sub_add_cancel hi]
  simp [dec,inc,he]

lemma legal_inc (ha : Legal B a) (i : Fin p) : Legal B (inc a i) ↔ a.2 i < B^a.1 := by
  constructor
  · intro h
    simpa only [inc,Function.update_self,Nat.succ_le_iff] using h i
  intro hi j
  by_cases he : j = i
  · subst j
    simpa only [inc,Function.update_self,Nat.succ_le_iff] using hi
  simpa only [inc,Function.update_of_ne he] using ha j

lemma legal_dec (ha : Legal B a) (i : Fin p) : Legal B (dec a i) := by
  intro j
  by_cases he : j = i
  · subst j
    simp only [dec,Function.update_self]
    exact (Nat.sub_le _ _).trans (ha i)
  simpa only [dec,Function.update_of_ne he] using ha j

theorem inc_legal_iff (hB : 4 ≤ B) (ha : Legal B a) (hb : Legal B b)
    (h : Near B k a b) (i : Fin p) : Legal B (inc a i) ↔ Legal B (inc b i) := by
  rw [legal_inc ha,legal_inc hb]
  rcases h with rfl | ⟨_,_,_,_,hu⟩
  · exact Iff.rfl
  have he := hu i
  have hp : 0 < B^k := pow_pos (by omega) _
  omega

theorem near_inc (hB : 4 ≤ B) (_ha : Legal B a) (_hb : Legal B b)
    (h : Near B (k+1) a b) (i : Fin p) : Near B k (inc a i) (inc b i) := by
  rcases h with rfl | ⟨hka,hkb,hr,hl,hu⟩
  · exact .inl rfl
  have hr' : Res B k a b := hr.mono (Nat.le_succ _)
  have hp : B^k < B^(k+1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
  refine .inr ⟨Nat.lt_of_succ_lt hka,Nat.lt_of_succ_lt hkb,?_,?_,?_⟩
  · intro j
    by_cases he : j = i
    · subst j
      simp only [inc,Function.update_self]
      exact Nat.ModEq.add_right 1 (hr' i)
    simpa only [inc,Function.update_of_ne he] using hr' j
  · intro j
    have hj := hl j
    by_cases he : j = i
    · subst j
      simp only [inc,Function.update_self]
      omega
    simp only [inc,Function.update_of_ne he]
    omega
  · intro j
    have hj := hu j
    by_cases he : j = i
    · subst j
      simp only [inc,Function.update_self]
      omega
    simp only [inc,Function.update_of_ne he]
    omega

theorem near_dec (hB : 4 ≤ B) (ha : Legal B a) (hb : Legal B b)
    (h : Near B (k+1) a b) (i : Fin p) : Near B k (dec a i) (dec b i) := by
  rcases h with rfl | ⟨hka,hkb,hr,hl,hu⟩
  · exact .inl rfl
  have hr' : Res B k a b := hr.mono (Nat.le_succ _)
  have hp : B^k < B^(k+1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
  have hlo := hl i
  refine .inr ⟨Nat.lt_of_succ_lt hka,Nat.lt_of_succ_lt hkb,?_,?_,?_⟩
  · intro j
    by_cases he : j = i
    · subst j
      simp only [dec,Function.update_self]
      exact Nat.ModEq.sub_right' (by omega : 1 ≤ a.2 i ↔ 1 ≤ b.2 i) (hr' i)
    simpa only [dec,Function.update_of_ne he] using hr' j
  · intro j
    have hj := hl j
    by_cases he : j = i
    · subst j
      simp only [dec,Function.update_self]
      omega
    simp only [dec,Function.update_of_ne he]
    omega
  · intro j
    have hj := hu j
    by_cases he : j = i
    · subst j
      have hai := ha i
      have hbi := hb i
      simp only [dec,Function.update_self]
      omega
    simp only [dec,Function.update_of_ne he]
    omega

end HTRange.A
