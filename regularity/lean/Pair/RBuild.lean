import Pair.RWorld
import Pair.RGram
import Pair.RModel
import Pair.ZInterface

/-! # From scalar Gram limits to the full marked tensor profile -/
noncomputable section
namespace HTPair.R
open MeasureTheory Filter

variable {d : Shape}

private theorem flat_transfer {U V Z : Probe d} (hf : flat (U - V)) (hz : err (V - Z)) :
    flat (U - Z) := by
  obtain ⟨B,hB,h⟩ := hf
  refine ⟨B,hB,?_⟩
  intro ε hε
  filter_upwards [h (ε/2) (half_pos hε), hz (ε/2) (half_pos hε)] with m hm hn
  intro y
  have e : (U - Z - (fun _ => B) : Probe d) = (U - V - (fun _ => B)) + (V - Z) := by
    abel
  rw [e, Pi.add_apply, Pi.add_apply]
  exact (norm_add_le ..).trans ((add_le_add (hm y) (hn y)).trans_eq (add_halves _))

variable {G : Type} [Group G] {a : G →* Maps d} {x : E d} {r β amp L R : ℝ}
    (W : WAnalytic x r β amp L) (P : Marked d G a W.N W.G R)

def theory (ha : 0 < amp) (hu : ∀ g, uniformD (a g)) : Theory (world P ha).prod a where
  U := probes W P
  uniform := hu
  stable := probes_regular W P hu
  add := probes_add W P
  smul := probes_smul W P
  weak := probes_weak W P hu
  gram := probes_gram W P hu
  move := probes_emp W P (world P ha) rfl rfl

/-- The scalar approximations hold for all the finitely many tensor entries
on the same tail. They therefore give a uniform error for the tensor. -/
theorem model_err (ha : 0 < amp) (hu : ∀ g, uniformD (a g)) (i : Fin d.p) :
    err (forms (W.f i) - model (theory W P ha hu) i) := by
  intro ε hε
  filter_upwards [eventually_all.mpr fun j => probes_approx W P i j ε hε] with m hm
  intro y
  refine (pi_norm_le_iff_of_nonneg hε.le).mpr ?_
  intro j
  rw [Real.norm_eq_abs]
  exact hm j y

theorem model_flat (ha : 0 < amp) (hu : ∀ g, uniformD (a g))
    (F : Fin d.p → G) (hf : ∀ i, flat (forms (a (F i)) - forms (W.f i))) (i : Fin d.p) :
    flat (forms (a (F i)) - model (theory W P ha hu) i) :=
  flat_transfer (hf i) (model_err W P ha hu i)

/-- The represented coefficient for each fixed label is the one tested
in the curl identity. It uses the frequency of the cell under test. -/
theorem model_long (hZ : ZLaw d) (ha : 0 < amp) (hL : 1 ≤ L)
    (hu : ∀ g, uniformD (a g)) (v : Values (theory W P ha hu))
    (g : G) (i : Fin d.p) (b : G) :
    ∀ᵐ y ∂P.μ.prod (law d),
      Longitudinal (trans (P.A b y.1) y.2.val) (v.V g i y b) :=
  hZ W P hL hu g i b (fun y => v.V g i y b) (v.mem g i b) (v.pair g i b)

end HTPair.R
