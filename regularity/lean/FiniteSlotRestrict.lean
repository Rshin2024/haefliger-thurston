import FiniteSlotTripleFill

/-!
# Reading the supported labels in a genuine product submodel
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Sector
open Placement.Linear (Model)
open Placement.Linear.Model Refinement FreeAbelianGroup

variable {M N : Model} {A : Action M} {C : Action N} {n : ℕ} (P : Sector C)

def embed (M : Model) : Map (both P.model M) (both N M) where
  f x := (x.1.val,x.2)
  based _ := rfl
  pull _ _ := rfl

open scoped Classical in
def recover (M : Model) : (both N M).A →+ (both P.model M).A :=
  Model.extend (M:=both N M) (fun _ x => if h : P.fits x.1
    then gen (M:=both P.model M) (⟨_,h⟩,x.2) else 0)

lemma recover_gen {x : (both N M).obj n} (h : P.fits x.1) :
    P.recover M (gen (M:=both N M) x) = gen (M:=both P.model M) (⟨_,h⟩,x.2) := by
  classical
  rw [recover,extend_gen,dite_eq_left h]

lemma left_inverse (z : (both P.model M).A) : P.recover M ((P.embed M).linear z) = z := by
  apply on_gen (M:=both P.model M) (f:=(P.recover M).comp (P.embed M).linear)
    (g:=AddMonoidHom.id _)
  intro k x
  rw [AddMonoidHom.comp_apply,Map.linear_gen,AddMonoidHom.id_apply]
  exact P.recover_gen (x:=(P.embed M).f x) x.1.property

lemma injective (M : Model) : Function.Injective (P.embed M).linear :=
  Function.LeftInverse.injective (P.left_inverse (M:=M))

lemma right_inverse {z : (both N M).A}
    (h : z ∈ span (both N M) n (fun x => P.fits x.1)) :
    (P.embed M).linear (P.recover M z) = z := by
  apply eq_of_span (f:=(P.embed M).linear.comp (P.recover M)) (g:=AddMonoidHom.id _) _ h
  rintro _ ⟨x,hx,rfl⟩
  rw [AddMonoidHom.comp_apply,P.recover_gen hx,Map.linear_gen,AddMonoidHom.id_apply]
  rfl

lemma embed_span {z : (both P.model M).A} (h : z ∈ (both P.model M).block n) :
    (P.embed M).linear z ∈ span (both N M) n (fun x => P.fits x.1) := by
  apply map_of_span _ h
  rintro _ ⟨x,rfl⟩
  rw [Map.linear_gen]
  exact span_gen (M:=both N M) (P:=fun x => P.fits x.1) x.1.property

lemma embed_test (S : Test C) (T : Test A) {z : (both P.model M).A}
    (h : z ∈ ((P.limit S).product T).ker n) : (P.embed M).linear z ∈ (S.product T).ker n := by
  apply map_of_span _ h
  rintro _ ⟨x,y,hxy,rfl⟩
  rw [map_sub,Map.linear_gen,Map.linear_gen]
  exact pair_gen (M:=both N M) (R:=(S.product T).same) hxy

lemma recover_test (S : Test C) (T : Test A) {z : (both N M).A}
    (h : z ∈ span (both N M) n (fun x => P.fits x.1))
    (k : z ∈ (S.product T).ker n) :
    P.recover M z ∈ ((P.limit S).product T).ker n := by
  have e := restrict_pairs ((S.product T).equiv n) h k
  apply map_of_span _ e
  rintro _ ⟨x,y,⟨hx,hy,hxy⟩,rfl⟩
  rw [map_sub,P.recover_gen hx,P.recover_gen hy]
  exact pair_gen (M:=both P.model M) (R:=((P.limit S).product T).same) hxy

lemma recover_cycle {W : Type} {z : Col W (both N M)}
    (h : ∀ w, z w ∈ span (both N M) n (fun x => P.fits x.1))
    (hd : (both N M).d.comp z = 0) :
    (both P.model M).d.comp ((P.recover M).comp z) = 0 := by
  apply AddMonoidHom.ext
  intro w
  apply P.injective M
  change (P.embed M).linear ((both P.model M).d (P.recover M (z w))) =
    (P.embed M).linear 0
  rw [← Map.commute,P.right_inverse (h w),map_zero]
  exact DFunLike.congr_fun hd w

end HaefligerThurston.FiniteSlot.Sector
