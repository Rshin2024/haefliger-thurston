import FiniteSlotProduct
import FiniteSlotAWTrace

/-!
# Product projections and comparison tests on either factor
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model)
open Placement.Linear.Model Refinement
open ThinArray.Slit (pairs pairs_grade pairs_iff)

variable {M N L : Model} {A : Action M} {C : Action N} {n : ℕ} {z : L.A}

namespace Product

variable (F : Product M N L)

def observe (T : Test A) (R : Test C) : Map L (both T.quotient R.quotient) where
  f x := (T.project.f (F.first.f x),R.project.f (F.second.f x))
  based n := Prod.ext (by rw [F.first.based,T.project.based]) (by rw [F.second.based,R.project.based])
  pull x v := Prod.ext (by rw [F.first.pull,T.project.pull]) (by rw [F.second.pull,R.project.pull])

def same (T : Test A) (R : Test C) (x y : L.obj n) :=
  T.same (F.first.f x) (F.first.f y) ∧ R.same (F.second.f x) (F.second.f y)

lemma observe_eq (T : Test A) (R : Test C) (x y : L.obj n) :
    F.same T R x y ↔ (F.observe T R).f x = (F.observe T R).f y := by
  rw [same,T.project_eq,R.project_eq]
  exact ⟨fun e => Prod.ext e.1 e.2,fun e => ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩⟩

lemma same_equiv (T : Test A) (R : Test C) (n : ℕ) : Equivalence (F.same (n:=n) T R) :=
  ⟨fun _ => ⟨(T.equiv _).refl _,(R.equiv _).refl _⟩,
    fun h => ⟨(T.equiv _).symm h.1,(R.equiv _).symm h.2⟩,
    fun h k => ⟨(T.equiv _).trans h.1 k.1,(R.equiv _).trans h.2 k.2⟩⟩

def ker (T : Test A) (R : Test C) (n : ℕ) := pairs L n (F.same T R)

lemma ker_iff (T : Test A) (R : Test C) :
    z ∈ F.ker T R n ↔ z ∈ L.grade n ∧ (F.observe T R).linear z = 0 :=
  pairs_iff _ (F.observe_eq T R)

lemma ker_grade {T : Test A} {R : Test C} (h : z ∈ F.ker T R n) : z ∈ L.grade n :=
  pairs_grade _ _ _ h

lemma ker_block {T : Test A} {R : Test C} (h : z ∈ F.ker T R n) : z ∈ L.block n :=
  L.grade_le _ (F.ker_grade h)

lemma ker_first {T : Test A} {R : Test C} (h : z ∈ F.ker T R n) :
    F.first.linear z ∈ T.ker n := by
  apply map_of_span _ h
  rintro _ ⟨x,y,hxy,rfl⟩
  rw [map_sub,Map.linear_gen,Map.linear_gen]
  exact pair_gen (R:=T.same) hxy.1

lemma ker_second {T : Test A} {R : Test C} (h : z ∈ F.ker T R n) :
    F.second.linear z ∈ R.ker n := by
  apply map_of_span _ h
  rintro _ ⟨x,y,hxy,rfl⟩
  rw [map_sub,Map.linear_gen,Map.linear_gen]
  exact pair_gen (R:=R.same) hxy.2

lemma pair_same (T : Test A) (R : Test C) (x y : M.obj n) (u v : N.obj n) :
    F.same T R (F.mix.pair x u) (F.mix.pair y v) ↔ T.same x y ∧ R.same u v := by
  rw [same,F.proj₁,F.proj₁,F.proj₂,F.proj₂]

lemma observe_pair (T : Test A) (R : Test C) (x : M.obj n) (u : N.obj n) :
    (F.observe T R).f (F.mix.pair x u) = (T.project.f x,R.project.f u) := by
  change (T.project.f (F.first.f _),R.project.f (F.second.f _)) = _
  rw [F.proj₁,F.proj₂]

lemma first_exact (T : Test C) :
    z ∈ F.ker (Test.exactly A) T n → F.first.linear z = 0 := by
  intro h
  apply eq_of_span (f:=F.first.linear) (g:=0) _ h
  rintro _ ⟨x,y,hxy,rfl⟩
  rw [map_sub,Map.linear_gen,Map.linear_gen,show F.first.f x = F.first.f y from hxy.1,sub_self,
    AddMonoidHom.zero_apply]

lemma second_exact (T : Test A) :
    z ∈ F.ker T (Test.exactly C) n → F.second.linear z = 0 := by
  intro h
  apply eq_of_span (f:=F.second.linear) (g:=0) _ h
  rintro _ ⟨x,y,hxy,rfl⟩
  rw [map_sub,Map.linear_gen,Map.linear_gen,show F.second.f x = F.second.f y from hxy.2,sub_self,
    AddMonoidHom.zero_apply]

end Product
end HaefligerThurston.FiniteSlot
