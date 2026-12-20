import Ortho.BarMetric

/-!
# A deformation on simplices preserving every face

Changing coordinates at the vertices conjugates the arrows. At the
final time each arrow is an isometry of the standard inner product.
-/
noncomputable section
namespace HaefligerThurston.Geometric.OrthoReduction
open scoped Topology unitInterval RealInnerProductSpace
open Hur (S insert)
variable {n k : ℕ} {X : Type} [TopologicalSpace X]

def reframe (A : Matrices n k) (F : IX k → G n) : Matrices n k where
  val i j := F j * A.val i j * (F i)⁻¹
  property := by
    constructor
    · intro i
      rw [A.property.identity,mul_one,mul_inv_cancel]
    · intro i j l
      rw [A.property.product i j l]
      simp only [mul_assoc,inv_mul_cancel_left]

def turn (t : S k) (A : Matrices n k) (s : I) : Matrices n k :=
  reframe A (fun i => (metric t A i).factor s)

lemma turn_apply (t : S k) (A : Matrices n k) (s : I) (i j : IX k) :
    (turn t A s).val i j =
    (metric t A j).factor s * A.val i j * ((metric t A i).factor s)⁻¹ := rfl

lemma turn_cont {t : X → S k} {A : X → Matrices n k} {s : X → I}
    (ht : Continuous t) (ha : Continuous A) (hs : Continuous s) :
    Continuous (fun x => turn (t x) (A x) (s x)) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have c : Continuous (fun x => (A x).val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp ha.subtype_val)
  exact (((metric_varies ht ha j).factor hs).mul c).mul
    ((metric_varies ht ha i).factor hs).inv

lemma turn_start (t : S k) (A : Matrices n k) : turn t A 0 = A := by
  apply Subtype.ext
  funext i j
  simp only [turn_apply,Form.factor_zero,one_mul,inv_one,mul_one]

lemma turn_fixed (t : S k) (U : Orthogonals n k) (s : I) :
    turn t (forget U) s = forget U := by
  apply Subtype.ext
  funext i j
  simp only [turn_apply,metric_standard,Form.factor_standard,one_mul,inv_one,mul_one]

lemma turn_face (t : S k) (A : Matrices n (k+1)) (p : IX (k+1)) (s : I) :
    turn t (restrictG _ p.succAbove A) s = restrictG _ p.succAbove (turn (insert p t) A s) := by
  apply Subtype.ext
  funext i j
  change _ = (turn (insert p t) A s).val (p.succAbove i) (p.succAbove j)
  rw [turn_apply,turn_apply,metric_face,metric_face]
  rfl

lemma turn_end (t : S k) (A : Matrices n k) (i j : IX k) :
    (turn t A 1).val i j ∈ orthogonal n := by
  intro x y
  rw [turn_apply]
  simp only [Units.val_mul,mul_apply_eq_comp]
  rw [Form.isometry,metric_transport,← Form.isometry,cancel_inv,cancel_inv]

def normalize (t : S k) (A : Matrices n k) : Orthogonals n k where
  val i j := ⟨_,turn_end t A i j⟩
  property := ⟨fun i => Subtype.ext ((turn t A 1).property.identity i),
    fun i j l => Subtype.ext ((turn t A 1).property.product i j l)⟩

lemma forget_normalize (t : S k) (A : Matrices n k) : forget (normalize t A) = turn t A 1 :=
  rfl

lemma normalize_forget (t : S k) (U : Orthogonals n k) : normalize t (forget U) = U :=
  forget_injective (turn_fixed t U 1)

lemma normalize_face (t : S k) (A : Matrices n (k+1)) (p : IX (k+1)) :
    normalize t (restrictG _ p.succAbove A) =
      restrictG _ p.succAbove (normalize (insert p t) A) :=
  forget_injective (turn_face t A p 1)

lemma normalize_cont {t : X → S k} {A : X → Matrices n k} (ht : Continuous t)
    (ha : Continuous A) : Continuous (fun x => normalize (t x) (A x)) := by
  have c := (turn_cont ht ha (continuous_const (y:=(1:I)))).subtype_val
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
  apply Continuous.subtype_mk
  exact (continuous_apply j).comp ((continuous_apply i).comp c)

end HaefligerThurston.Geometric.OrthoReduction
