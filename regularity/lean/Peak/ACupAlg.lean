import Peak.ACupDefs
import Peak.ATelescope

/-! Moving the evaluation point through a bar face, before summing the cup product. -/
noncomputable section
namespace Peak.A

variable {d : Shape} {F : Fin d.p → El d} {H : Finset (El d)}

private theorem suffix_start (O : Orbit F H) {m : ℕ} (b : Fin m → El d) (x : O.Q)
    {a : ℕ} (ha : a < m) :
    suffixAct O b a x = O.act (b ⟨a,ha⟩) (suffixAct O b (a+1) x) := by
  rw [suffixAct, dite_eq_left ha, Equiv.Perm.mul_apply]

private theorem suffix_end (O : Orbit F H) {m : ℕ} (b : Fin m → El d) (x : O.Q) :
    suffixAct O b m x = x := by
  rw [suffixAct, dite_eq_right (Nat.lt_irrefl m)]
  rfl

/-- The last face needs a moved endpoint. On all other faces the last action
is already contained in the word. -/
private theorem suffix_face (O : Orbit F H) (b : Fin (d.p+1) → El d)
    (j : Fin (d.p+2)) (x : O.Q) (a : ℕ) (ha : a ≤ d.p) :
    suffixAct O (M.face j b) a
        (if j = Fin.last (d.p+1) then O.act (b (Fin.last d.p)) x else x) =
      if j.val ≤ a then suffixAct O b (a+1) x else suffixAct O b a x := by
  by_cases he : a = d.p
  · subst a
    rw [suffix_end]
    by_cases hj : j.val ≤ d.p
    · have hlast : j ≠ Fin.last (d.p+1) := by
        intro eq
        rw [eq, Fin.val_last] at hj
        omega
      rw [ite_eq_right hlast, ite_eq_left hj, suffix_end]
    · have hlast : j = Fin.last (d.p+1) := Fin.ext (by rw [Fin.val_last]; omega)
      rw [ite_eq_left hlast, ite_eq_right hj, suffix_start O b x (Nat.lt_succ_self _),
        suffix_end]
      rfl
  have h : a < d.p := by omega
  rw [suffix_start O (M.face j b) _ h, suffix_face O b j x (a+1) h, M.face]
  by_cases hj : j.val ≤ a
  · have hj' : j.val ≤ a+1 := by omega
    simp only [hj, hj', ↓reduceIte]
    exact (suffix_start O b x (show a+1 < d.p+1 by omega)).symm
  by_cases hs : j.val = a+1
  · have hj' : j.val ≤ a+1 := hs.le
    simp only [hj, ite_eq_left hs, hj', ↓reduceIte]
    rw [O.mul, suffix_start O b x (show a < d.p+1 by omega),
      suffix_start O b x (show a+1 < d.p+1 by omega)]
    rfl
  · have hj' : ¬j.val ≤ a+1 := by omega
    simp only [hj, hs, hj', ↓reduceIte]
    exact (suffix_start O b x (show a < d.p+1 by omega)).symm
termination_by d.p-a
decreasing_by omega

private theorem factor_face (O : Orbit F H) (b : Fin (d.p+1) → El d)
    (j : Fin (d.p+2)) (x : O.Q) (i : Fin d.p) :
    O.W (M.face j b i) (tailAct O (M.face j b) i
        (if j = Fin.last (d.p+1) then O.act (b (Fin.last d.p)) x else x)) i =
      if j.val ≤ i.val then O.W (b i.succ) (suffixAct O b (i.val+2) x) i
      else if j.val = i.val+1 then
        O.W (b i.castSucc) (suffixAct O b (i.val+1) x) i +
        O.W (b i.succ) (suffixAct O b (i.val+2) x) i
      else O.W (b i.castSucc) (suffixAct O b (i.val+1) x) i := by
  rw [tailAct, suffix_face O b j x (i.val+1) i.isLt, M.face]
  by_cases hj : j.val ≤ i.val
  · have hj' : j.val ≤ i.val+1 := by omega
    simp only [hj, hj', ↓reduceIte]
  by_cases hs : j.val = i.val+1
  · have hj' : j.val ≤ i.val+1 := hs.le
    simp only [hj, ite_eq_left hs, hj', ↓reduceIte]
    rw [O.rule, suffix_start O b x (show i.val+1 < d.p+1 by omega)]
    rfl
  · have hj' : ¬j.val ≤ i.val+1 := by omega
    simp only [hj, hs, hj', ↓reduceIte]

theorem cupTerm_face (O : Orbit F H) (b : Fin (d.p+1) → El d) (x : O.Q) :
    (∑ j : Fin (d.p+2), (-1:ℝ)^j.val * cupTerm O (M.face j b)
      (if j = Fin.last (d.p+1) then O.act (b (Fin.last d.p)) x else x)) = 0 := by
  simp only [cupTerm, factor_face]
  exact cup_telescope
    (fun i : Fin d.p => O.W (b i.castSucc) (suffixAct O b (i.val+1) x) i)
    (fun i : Fin d.p => O.W (b i.succ) (suffixAct O b (i.val+2) x) i)

end Peak.A
