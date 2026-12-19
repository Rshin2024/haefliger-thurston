import FiniteSlotReduction

/-!
# The constant-section correction for diagonal chains

Selecting basis labels according to an additional gap can change the
projection to the other slots. Subtract its extension by the constant
finite-slot simplex. On the kernel of the projection this correction
is already the identity.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.System
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Set Filter
open ThinArray.Slit (pairs)
open FreeAbelianGroup

variable {M : Model} {A : Action M} {E J W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {P : Sector (slotAction E)} {Q : Test (slotAction E)}
  {z : (slots E M).A}

def reset (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Model) :
    Map (slots E M) (slots E M) where
  f x := (Plot.base,x.2)
  based _ := rfl
  pull _ f := Prod.ext (Plot.pull_base (AffinePlot.corner ∘ f)).symm rfl

def reduce (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Model) :=
  AddMonoidHom.id (slots E M).A - (reset E M).linear

lemma reduce_id (h : z ∈ (drop A E).ker n) : reduce E M z = z := by
  have e : (reset E M).linear z = 0 := by
    apply eq_of_span (f:=(reset E M).linear) (g:=0) _ h
    rintro _ ⟨x,y,hxy,rfl⟩
    have hy : (reset E M).f x = (reset E M).f y := Prod.ext rfl hxy.2
    rw [map_sub,Map.linear_gen,Map.linear_gen,hy,sub_self,AddMonoidHom.zero_apply]
  rw [reduce,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,e,sub_zero]

lemma reduce_drop (A : Action M) (h : z ∈ (slots E M).block n) : reduce E M z ∈ (drop A E).ker n := by
  apply map_of_span _ h
  rintro _ ⟨x,rfl⟩
  rw [reduce,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,Map.linear_gen]
  exact pair_gen (M:=slots E M) (R:=(drop A E).same) ⟨True.intro,rfl⟩

lemma reduce_test (T : Test A) (h : z ∈ (Q.product T).ker n) :
    reduce E M z ∈ (Q.product T).ker n := by
  apply AddSubgroup.sub_mem _ h
  apply map_of_span (f:=(reset E M).linear) _ h
  rintro _ ⟨x,y,hxy,rfl⟩
  rw [map_sub,Map.linear_gen,Map.linear_gen]
  exact pair_gen (M:=slots E M) (R:=(Q.product T).same) ⟨(Q.equiv _).refl _,hxy.2⟩

lemma reduce_span (P : Sector (slotAction E))
    (h : z ∈ span (slots E M) n (fun x => P.fits x.1)) :
    reduce E M z ∈ span (slots E M) n (fun x => P.fits x.1) := by
  apply AddSubgroup.sub_mem _ h
  apply map_of_span (f:=(reset E M).linear) _ h
  rintro _ ⟨x,_,rfl⟩
  rw [Map.linear_gen]
  exact span_gen (M:=slots E M) (P:=fun x => P.fits x.1) (P.base _)

def retain (M : Model) (U : Set E) (n : ℕ) : (slots E M).A →+ (slots E M).A :=
  (reduce E M).comp (select (M:=slots E M) (n:=n) (fun x => Gap U x.1))

variable {U V S : Set E}

lemma retain_id (h : z ∈ (drop A E).ker n)
    (p : z ∈ span (slots E M) n (fun x => Gap U x.1)) : retain M U n z = z := by
  rw [retain,AddMonoidHom.comp_apply,select_id p,reduce_id h]

lemma retain_drop (A : Action M) (h : z ∈ (slots E M).block n) :
    retain M U n z ∈ (drop A E).ker n :=
  reduce_drop A (span_le _ (select_mem _ h))

lemma retain_gap (h : z ∈ (slots E M).block n) :
    retain M U n z ∈ span (slots E M) n (fun x => Gap U x.1) :=
  reduce_span (withGap U) (select_mem _ h)

lemma retain_span (P : Sector (slotAction E))
    (h : z ∈ span (slots E M) n (fun x => P.fits x.1)) :
    retain M U n z ∈ span (slots E M) n (fun x => P.fits x.1) :=
  reduce_span P (span_mono (fun _ hx => hx.1) (select_both _ h))

lemma retain_test (T : Test A) (e : ∀ x y : Plot E n, Look S x y → (Gap U x ↔ Gap U y))
    (h : z ∈ ((see S).product T).ker n) : retain M U n z ∈ ((see S).product T).ker n :=
  reduce_test (Q:=see S) T (select_pairs (M:=slots E M) (P:=fun x => Gap U x.1)
    (R:=((see S).product T).same) (fun _ _ k => e _ _ k.1) h)

end HaefligerThurston.FiniteSlot.System
