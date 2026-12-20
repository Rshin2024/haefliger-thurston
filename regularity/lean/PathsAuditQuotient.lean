import PathsAuditCorners
import AffinePlotSimplicial

/-!
# The actual quotient by constant right translation

Use families on the closed simplex which are locally smooth up to
corners with one common compact support, and take a literal quotient.
Pullback on these classes is precomposition without normalization.
-/

noncomputable section
namespace HaefligerThurston.Paths.Audit
open Rapid AffinePlot Set Filter Topology
open scoped Classical ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n m : ℕ} {f : Point n → Diff E} {r : ℝ}

abbrev Families (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  {f : Point n → Diff E // Corners f}

def right (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    Setoid (Families E n) where
  r x y := ∃ u : Diff E, ∀ t, x.val t=y.val t*u
  iseqv := {
    refl x := ⟨1,fun _ => (mul_one _).symm⟩
    symm := by
      rintro x y ⟨g,h⟩
      exact ⟨g⁻¹,fun t => by rw [h,mul_inv_cancel_right]⟩
    trans := by
      rintro x y z ⟨g,h⟩ ⟨v,b⟩
      exact ⟨v*g,fun t => by rw [h,b,mul_assoc]⟩ }

abbrev Classes (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  Quotient (right E n)

def classOf (x : Families E n) : Classes E n := Quotient.mk (right E n) x

lemma class_iff (x y : Families E n) :
    classOf x=classOf y ↔ ∃ u : Diff E, ∀ t, x.val t=y.val t*u :=
  Quotient.eq

variable [FiniteDimensional ℝ E]

def normalize : Classes E n → Plot E n :=
  Quotient.lift (fun x : Families E n => Plot.normalize x.val (extend x.property))
    (fun _ _ h => (Plot.normalize_eq _ _).mpr h)

def representative (x : Plot E n) : Classes E n :=
  classOf ⟨x.val,corners x.smooth⟩

lemma normalized (x : Plot E n) : normalize (representative x)=x :=
  Plot.normalized x

lemma represents (x : Classes E n) : representative (normalize x)=x := by
  induction x using Quotient.inductionOn with
  | _ f =>
    apply Quotient.sound
    exact ⟨(f.val (last n))⁻¹,fun _ => rfl⟩

def bijection (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) : Classes E n ≃ Plot E n :=
  ⟨normalize,representative,represents,normalized⟩

def compose (x : Families E n) (v : Fin (m+1) → Point n) : Families E m :=
  ⟨_,corners ((extend x.property).pull v)⟩

def pull (v : Fin (m+1) → Point n) : Classes E n → Classes E m :=
  Quotient.map (fun x => compose x v) (by
    rintro x y ⟨u,e⟩
    exact ⟨u,fun t => e (bary v t)⟩)

lemma pull_class (v : Fin (m+1) → Point n) (x : Families E n) :
    pull v (classOf x)=classOf (compose x v) := rfl

lemma normalize_pull (v : Fin (m+1) → Point n) (x : Classes E n) :
    normalize (pull v x) = (normalize x).pull v := by
  induction x using Quotient.inductionOn with
  | _ f =>
    apply Plot.ext
    intro t
    rw [Plot.pull_apply]
    change f.val (bary v t) * (f.val (bary v (last m)))⁻¹ =
      (f.val (bary v t)*(f.val (last n))⁻¹)*
        (f.val (v (Fin.last m))*(f.val (last n))⁻¹)⁻¹
    rw [last,bary_corner,mul_inv_rev,inv_inv,← mul_assoc,inv_mul_cancel_right]

end HaefligerThurston.Paths.Audit
