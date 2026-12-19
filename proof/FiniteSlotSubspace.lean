import FiniteSlotResult
import FiniteSlotAgreement

/-!
# Affine submodels and quotients by affine-stable observations
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model)
open Placement.Linear.Model Refinement
open ThinArray.Slit (pairs pairs_grade pairs_iff)
open AffinePlot (Point corner bary)

variable {n m : ℕ} {M N : Model} {A : Action M} {C : Action N}

structure Sector (A : Action M) where
  fits : ∀ {n}, M.obj n → Prop
  base : ∀ n, fits (M.base n)
  sample : ∀ {n m} {x : M.obj n}, fits x → ∀ v : Fin (m+1) → Point n, fits (A.sample x v)

namespace Sector

variable (U : Sector A)

lemma pull {x : M.obj n} (h : U.fits x) (f : Fin (m+1) → Fin (n+1)) :
    U.fits (M.pull x f) := by rw [← A.corner]; exact U.sample h _

abbrev model : Model where
  obj n := {x : M.obj n // U.fits x}
  base n := ⟨_,U.base n⟩
  vertex x := Subtype.ext (M.vertex x.val)
  pull x f := ⟨_,U.pull x.property f⟩
  identity x := Subtype.ext (M.identity x.val)
  base_pull _ := Subtype.ext (M.base_pull _)
  comp x f g := Subtype.ext (M.comp x.val f g)

def action : Action U.model where
  sample x v := ⟨_,U.sample x.property v⟩
  based v := Subtype.ext (A.based v)
  corner x f := Subtype.ext (A.corner x.val f)
  compose x v u := Subtype.ext (A.compose x.val v u)

def inclusion : Map U.model M where
  f x := x.val
  based _ := rfl
  pull _ _ := rfl

def product (V : Sector C) : Sector (A.product C) where
  fits x := U.fits x.1 ∧ V.fits x.2
  base n := ⟨U.base n,V.base n⟩
  sample e v := ⟨U.sample e.1 v,V.sample e.2 v⟩

def all (A : Action M) : Sector A where
  fits _ := True
  base _ := True.intro
  sample _ _ := True.intro

def limit (F : Test A) : Test U.action where
  same x y := F.same x.val y.val
  equiv _ := ⟨fun _ => (F.equiv _).refl _,fun h => (F.equiv _).symm h,
    fun h k => (F.equiv _).trans h k⟩
  sample h v := F.sample h v

end Sector

namespace Test

variable (T : Test A)

lemma pull {x y : M.obj n} (h : T.same x y) (f : Fin (m+1) → Fin (n+1)) :
    T.same (M.pull x f) (M.pull y f) := by
  rw [← A.corner,← A.corner]
  exact T.sample h _

def classes (n : ℕ) : Setoid (M.obj n) := ⟨T.same,T.equiv n⟩

abbrev quotient : Model where
  obj n := Quotient (T.classes n)
  base n := Quotient.mk _ (M.base n)
  vertex x := Quotient.inductionOn x (fun y => congrArg (Quotient.mk _) (M.vertex y))
  pull x f := Quotient.map (fun y => M.pull y f) (fun _ _ e => T.pull e f) x
  identity x := Quotient.inductionOn x (fun y => congrArg (Quotient.mk _) (M.identity y))
  base_pull f := congrArg (Quotient.mk _) (M.base_pull f)
  comp x f g := Quotient.inductionOn x (fun y => congrArg (Quotient.mk _) (M.comp y f g))

def project : Map M T.quotient where
  f x := Quotient.mk _ x
  based _ := rfl
  pull _ _ := rfl

lemma project_eq (x y : M.obj n) : T.same x y ↔ T.project.f x = T.project.f y :=
  ⟨@Quotient.sound _ (T.classes n) x y,@Quotient.exact _ (T.classes n) x y⟩

def ker (n : ℕ) := pairs M n T.same

lemma ker_iff {z : M.A} : z ∈ T.ker n ↔ z ∈ M.grade n ∧ T.project.linear z = 0 :=
  pairs_iff _ T.project_eq

lemma ker_grade {z : M.A} (hz : z ∈ T.ker n) : z ∈ M.grade n := pairs_grade _ _ _ hz

lemma ker_block {z : M.A} (hz : z ∈ T.ker n) : z ∈ M.block n := M.grade_le n (T.ker_grade hz)

lemma ker_d {z : M.A} (hz : z ∈ T.ker (n+1)) : M.d z ∈ T.ker n := by
  rw [ker_iff] at *
  exact ⟨d_grade hz.1,by rw [← T.project.commute,hz.2,map_zero]⟩

def product (V : Test C) : Test (A.product C) where
  same x y := T.same x.1 y.1 ∧ V.same x.2 y.2
  equiv _ := ⟨fun _ => ⟨(T.equiv _).refl _,(V.equiv _).refl _⟩,
    fun e => ⟨(T.equiv _).symm e.1,(V.equiv _).symm e.2⟩,
    fun e h => ⟨(T.equiv _).trans e.1 h.1,(V.equiv _).trans e.2 h.2⟩⟩
  sample e v := ⟨T.sample e.1 v,V.sample e.2 v⟩

end Test
end HaefligerThurston.FiniteSlot
