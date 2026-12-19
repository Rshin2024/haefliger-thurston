import FourierCenterChart
import WallChart
/-!
# The Wall coordinate instance and the cancellation identities

The kernel coordinate can itself be large. Bounds below will use
the coordinate after subtracting the reference of a base vertex.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Center
open Smooth Prefix Prefix.Graded Prefix.Torus Wall.Tuples Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n : ℕ} {t : ℝ}
    (b : UpperBlock ι H n)

def coords (t : ℝ) : Coords b.space (Low ι H n) (High ι H n) where
  split := components b t
  inject := inject b
  lower := lower ι H n
  ref := ref b t
  anti := anti b t
  proj := proj b t
  act := act b t
  rev := rev b t
  rev' := rev' b t

lemma section_point (t : ℝ) (u v : Low ι H n) :
    (coords b t).sectionPoint u v = Stage.corrected t u v := ref_join b t u v

def adjusted (t : ℝ) (x : High ι H n) (u : Low ι H n) := first b t x * anti b t u
def offset (t : ℝ) (u v : Low ι H n) := ref b t u * anti b t v
def rectangle (t : ℝ) (x y : High ι H n) := join b t (first b t x) (lower ι H n y)
def restore (t : ℝ) (z : b.space) (u v : Low ι H n) := join b t (z*ref b t u) v

lemma offset_right (t : ℝ) (u v : Low ι H n) :
    offset b t u v * ref b t v = ref b t u := by rw [offset,mul_assoc,rev,mul_one]

lemma adjusted_right (t : ℝ) (x : High ι H n) (u : Low ι H n) :
    adjusted b t x u * ref b t u = first b t x := by rw [adjusted,mul_assoc,rev,mul_one]

lemma recenter (t : ℝ) (x : High ι H n) (u v : Low ι H n) :
    adjusted b t x u * offset b t u v = adjusted b t x v := by
  rw [offset,←mul_assoc,adjusted_right,adjusted]

lemma restore_recenter (t : ℝ) (z : b.space) (u v w : Low ι H n) :
    restore b t (z*offset b t u v) v w = restore b t z u w := by
  rw [restore,restore,mul_assoc,offset_right]

lemma rectangle_restore (t : ℝ) (x y : High ι H n) (u : Low ι H n) :
    rectangle b t x y = restore b t (adjusted b t x u) u (lower ι H n y) := by
  rw [rectangle,restore,adjusted_right]

lemma self_rectangle (t : ℝ) (x : High ι H n) : rectangle b t x x = x :=
  (components b t).symm_apply_apply x

lemma offset_top (t : ℝ) (u v : Low ι H n) :
    (inject b (offset b t u v)).jet (n+2) = Stage.difference t u v := by
  rw [offset,map_mul,add_jet,Pi.add_apply,ref_top,anti,inject_reverse,Stage.inv_jet,
    Pi.neg_apply,ref_top,Stage.difference,smul_sub,sub_eq_add_neg]

lemma adjusted_top (t : ℝ) (x : High ι H n) (u : Low ι H n) :
    (inject b (adjusted b t x u)).jet (n+2) = x.jet (n+2) +
      Stage.difference t (lower ι H n x) u := by
  have e : x = inject b (adjusted b t x u) * Stage.corrected t u (lower ι H n x) := by
    rw [←restored,adjusted_right]
    exact (self_rectangle b t x).symm
  have q := congrArg (fun g => Stage.jet g (n+2)) e
  rw [add_jet,Pi.add_apply,show (Stage.corrected t u (lower ι H n x)).jet (n+2) =
    Stage.difference t u (lower ι H n x) from ite_eq_left rfl] at q
  rw [q,Stage.difference,Stage.difference,smul_sub,smul_sub]
  abel

lemma field_add (t : ℝ) (z : b.space) (x : High ι H n) :
    Stage.field t (inject b z * x) =
      Stage.field t (inject b z) + Stage.field t x := by
  simp only [Stage.field,total,add_jet,Pi.add_apply,smul_add,Finset.sum_add_distrib]

lemma field_first (ht : 0<t) (x : High ι H n) :
    Stage.field t (inject b (first b t x)) = Stage.field t x := by
  have e := congrArg (Stage.field t) (self_rectangle b t x)
  rwa [rectangle,join,field_add,field_zero ht,add_zero] at e

lemma field_rectangle (ht : 0<t) (x y : High ι H n) :
    Stage.field t (rectangle b t x y) = Stage.field t x := by
  rw [rectangle,join,field_add,field_zero ht,add_zero,field_first b ht]

lemma field_adjusted (ht : 0<t) (x : High ι H n) (u : Low ι H n) :
    Stage.field t (inject b (adjusted b t x u)) = Stage.field t x - Stage.field t u := by
  have he : Stage.field t (inject b (ref b t u)) = Stage.field t u := by
    rw [inject_apply,Stage.Last.field_eq,←inject_apply,ref_top,
      smul_inv_smul₀ (pow_pos ht _).ne']
  have hn : Stage.field t ((inject b (ref b t u))⁻¹) = -Stage.field t (inject b (ref b t u)) := by
    simp only [Stage.field,Stage.inv_jet,total_neg]
  rw [adjusted,map_mul,field_add,field_first b ht,anti,inject_reverse,hn,he,sub_eq_add_neg]

lemma rectangle_jet (t : ℝ) (x y : High ι H n) :
    (rectangle b t x y).jet = (inject b (adjusted b t x (lower ι H n y))).jet +
      (Stage.pad (Nat.le_succ n) (lower ι H n y)).jet := by
  rw [rectangle_restore b t x y (lower ι H n y),restore,restored,Stage.anchor,add_jet]

end HaefligerThurston.Fourier.Center
