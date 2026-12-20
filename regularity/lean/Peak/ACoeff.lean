import Peak.ACoeffHit
import Peak.AMass
import Peak.AFlat

/-! A flat perturbation is invisible to every masked probe. At positive
mass the normalized witness value is the indicator of the identity class. -/
noncomputable section
namespace Peak.A
open Filter
open scoped Topology Classical

variable {d : Shape} {ι L : Type} [Fintype ι] [Fintype L]
  {f : Fin d.p → Maps d} {A : ι → Maps d} {e : ι}
  {m C : ℝ} {P : Packet d ι L}

private theorem compare_flat (h : TestOK f A e m C P) (l : L) {U V : Probe d}
    (hu : good U) (hv : good V) (hd : flat (U - V)) (i : Fin d.p) (a : ι) :
    tdot U (P.U i l a) = tdot V (P.U i l a) := by
  have hz := tdot_flat (hu.sub hv) (h.regular i l a) hd (h.weak i l a)
  rw [tdot_sub hu hv (h.regular i l a)] at hz
  exact sub_eq_zero.mp hz

theorem coeff_same (h : TestOK f A e m C P) (l : L)
    {g k : Maps d} (hg : uniformD g) (hk : uniformD k) (hd : flat (forms g - forms k))
    (i : Fin d.p) (a : ι) : coeff P l g i a = coeff P l k i a := by
  rw [coeff, coeff, compare_flat h l hg.good hk.good hd i a]

theorem coeff_zero (h : TestOK f A e m C P) (l : L) {g : Maps d} (hg : uniformD g)
    (hd : flat (forms g)) (i : Fin d.p) (a : ι) : coeff P l g i a = 0 := by
  rw [coeff, tdot_flat hg.good (h.regular i l a) hd (h.weak i l a), zero_div]

theorem coeff_hit (h : TestOK f A e m C P) (hf : ∀ j, uniformD (f j))
    {l : L} (hl : 0 < mass P l) (i j : Fin d.p) (a : ι) :
    coeff P l (f j) i a = if i = j ∧ P.rep l a = P.rep l e then 1 else 0 := by
  exact coeff_hit_of_witness h hf hl i j a (mass_lim h l)
    (compare_flat h l (hf j).good (h.witness j).1 (flat_err (h.witness j).2) i)

end Peak.A
