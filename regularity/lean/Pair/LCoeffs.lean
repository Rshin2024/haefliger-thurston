import Pair.LEnergy

/-!
# Scalar coefficients for the two-color construction

Each tensor is tested on the inverse image of the normalized frequency.
The resulting scalar retains the original witness amplitude. Countability
is used to impose longitudinality at all labels in the energy estimate.
-/
noncomputable section
namespace HTPair
open MeasureTheory Filter
variable {d : Shape} {G : Type} [Group G] [Countable G]
  {P : Dynamics d G} {F : Fin d.p → G} {flatG : G → Prop}

def TensorData.coeffs (data : TensorData P F flatG) : Coeffs P F flatG where
  V g i y a q := Local.evaluate P y a q (data.V g i y a q)
  V_meas g i a :=
    Local.evaluate_meas P a (fun x => data.V g i x.1 a x.2) (data.V_meas g i a)
  V_tie g i a b := by
    filter_upwards [data.V_tie g i a b] with x he
    intro ht
    unfold Local.evaluate
    rw [Local.direction_tie P ht,he ht]
  V_mul g h i a := by
    filter_upwards [data.V_mul g h i a] with x he
    rw [he,Local.evaluate_mul]
  V_flat g hg i a := by
    filter_upwards [data.V_flat g hg i a] with x he
    rw [he,Local.evaluate_zero]
  energy := Local.energy data
  hit i j a := by
    filter_upwards [data.hit i j a] with x he
    intro hij ht
    rw [he hij ht,Local.evaluate_hit P ht]
  miss i j a := by
    filter_upwards [data.miss i j a] with x he
    intro hn
    rw [he hn,Local.evaluate_zero]

#print axioms Longitudinal.scalar
#print axioms Local.evaluate_mul
#print axioms Local.evaluate_hit
#print axioms Local.evaluate_meas
#print axioms Local.evaluate_energy_eq
#print axioms Local.energy
#print axioms TensorData.coeffs

end HTPair
