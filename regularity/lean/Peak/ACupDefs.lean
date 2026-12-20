import Peak.AOrbitDefs
import Peak.MBar

/-! Ordered suffix actions and the pointwise cup product of the orbit cocycles. -/
noncomputable section
namespace Peak.A

variable {d : Shape} {F : Fin d.p → El d} {H : Finset (El d)}

/-- The entry at position a acts after the entries to its right. -/
def suffixAct (O : Orbit F H) {m : ℕ} (b : Fin m → El d) (a : ℕ) : Equiv.Perm O.Q :=
  if ha : a < m then O.act (b ⟨a,ha⟩) * suffixAct O b (a+1) else 1
termination_by m-a
decreasing_by omega

def tailAct (O : Orbit F H) (b : Fin d.p → El d) (i : Fin d.p) : Equiv.Perm O.Q :=
  suffixAct O b (i.val+1)

def cupTerm (O : Orbit F H) (b : Fin d.p → El d) (x : O.Q) : ℝ :=
  ∏ i, O.W (b i) (tailAct O b i x) i

private theorem suffixAct_fix (O : Orbit F H) {m : ℕ} (b : Fin m → El d) (x : O.Q)
    (h : ∀ i, O.act (b i) x = x) (a : ℕ) : suffixAct O b a x = x := by
  rw [suffixAct]
  split
  · rw [Equiv.Perm.mul_apply, suffixAct_fix O b x h (a+1), h]
  · rfl
termination_by m-a
decreasing_by omega

theorem tailAct_fix (O : Orbit F H) (b : Fin d.p → El d) (x : O.Q)
    (h : ∀ i, O.act (b i) x = x) (i : Fin d.p) : tailAct O b i x = x :=
  suffixAct_fix O b x h _

end Peak.A
