import FullSlotMaskSet
import AssemblyArrays

/-!
# Actual slot projections and the finite cancellation section
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Full
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Set Filter Assembly FreeAbelianGroup

variable {M : Model} {A : Action M} {I E B J : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (D : Full I E B J A) {n : ℕ}

abbrev Label (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Σ n, (FiniteSlot.model E).obj n

def label (x : Σ n, D.model.obj n) (i : I) : Label E := ⟨x.1,x.2.slot i⟩

lemma label_inj (i : I) : Function.Injective D.label := by
  rintro ⟨n,x⟩ ⟨m,y⟩ e
  obtain rfl : n = m := congrArg Sigma.fst (congrFun e i)
  have h : x = y := Entry.ext (fun j => eq_of_heq (Sigma.mk.inj (congrFun e j)).2)
  rw [h]

def encode : D.model.A →+ FreeAbelianGroup (I → Label E) := FreeAbelianGroup.map D.label

lemma encode_gen (x : D.Entry n) :
    D.encode (gen (M:=D.model) x) = of (D.label ⟨n,x⟩) := FreeAbelianGroup.map_of _ _

lemma encode_inj (i : I) : Function.Injective D.encode := by
  have : Nonempty (Σ n, D.model.obj n) := ⟨⟨0,D.model.base 0⟩⟩
  apply Function.LeftInverse.injective (g:=FreeAbelianGroup.map (Function.invFun D.label))
  intro z
  change FreeAbelianGroup.map _ (FreeAbelianGroup.map D.label z) = z
  have e : Function.invFun D.label ∘ D.label = id :=
    funext (Function.leftInverse_invFun (D.label_inj i))
  rw [Patterns.map_map,e]
  exact FreeAbelianGroup.map_id_apply _

def evaluate : D.model.A →+ (I → (FiniteSlot.model E).A) :=
  AddMonoidHom.pi (fun i => (D.atSlot i).linear)

lemma read_encode (z : D.model.A) (i : I) : Patterns.read i (D.encode z) = D.evaluate z i := by
  apply on_gen (f:=(Patterns.read i).comp D.encode) (g:=(D.atSlot i).linear)
  intro n x
  rw [AddMonoidHom.comp_apply,D.encode_gen,Map.linear_gen]
  exact FreeAbelianGroup.map_of _ _

end HaefligerThurston.FiniteSlot.Full

namespace HaefligerThurston.FiniteSlot.Splicing
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Set Filter Assembly FreeAbelianGroup

variable {M : Model} {A : Action M} {I E B J : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Full I E B J A}
  (U : Splicing D) {n : ℕ}

private lemma map_value {X Y : Type} (f : X → Y) (x : X) :
    FreeAbelianGroup.map f (of x) = of (f x) := FreeAbelianGroup.map_of _ _

lemma encode_mask (S : Set I) {z : D.model.A} (h : z ∈ D.model.block n) :
    D.encode ((U.mask S).linear z) =
      FreeAbelianGroup.map (Patterns.rawCut (⟨n,Plot.base⟩ : Full.Label E) S) (D.encode z) := by
  apply eq_of_span (f:=D.encode.comp (U.mask S).linear)
    (g:=(FreeAbelianGroup.map (Patterns.rawCut ⟨n,Plot.base⟩ S)).comp D.encode) _ h
  rintro _ ⟨x,rfl⟩
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Map.linear_gen,D.encode_gen,D.encode_gen,
    map_value]
  apply congrArg FreeAbelianGroup.of
  funext i
  change (⟨n,((U.mask S).f x).slot i⟩ : Full.Label E) = Patterns.rawCut _ _ _ _
  classical
  by_cases hi : i ∈ S
  · rw [U.inside hi,Patterns.rawCut,ite_eq_left hi];rfl
  rw [U.outside hi,Patterns.rawCut,ite_eq_right hi]

lemma eval_mask (S : Set I) {z : D.model.A} (h : z ∈ D.model.grade n) :
    D.evaluate ((U.mask S).linear z) = clip S (D.evaluate z) := by
  apply eq_of_span (f:=D.evaluate.comp (U.mask S).linear) (g:=(clip S).comp D.evaluate) _ h
  rintro _ ⟨x,rfl⟩
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Map.linear_red]
  funext i
  change (D.atSlot i).linear (red ((U.mask S).f x)) = _
  rw [Map.linear_red]
  classical
  by_cases hi : i ∈ S
  · rw [clip_apply,ite_eq_left hi]
    change red ((D.atSlot i).f _) = (D.atSlot i).linear (red x)
    rw [Map.linear_red]
    exact congrArg (red (M:=FiniteSlot.model E)) (U.inside hi x)
  rw [clip_apply,ite_eq_right hi]
  exact (congrArg (red (M:=FiniteSlot.model E)) (U.outside hi x)).trans (red_base _ n)

def slots (P : Domain D.model.complex) (h : P.Respects U.masks) :
    Slots I (FiniteSlot.model E).A D.model.A where
  X := P.C
  bottom z hz := d_bottom (D.model.grade_le 0 (P.small 0 hz))
  mask := P.masks U.masks h
  d _ := (FiniteSlot.model E).d
  eval := D.evaluate
  diff _ z _ := funext fun i => (D.atSlot i).commute z
  restrict S _ _ hz := U.eval_mask S (P.small _ hz)
  raw n z hz := by
    refine ⟨Full.Label E,⟨n,Plot.base⟩,D.encode z,fun i e => (D.read_encode z i).trans e,?_⟩
    rintro S ⟨i,_⟩ e
    apply D.encode_inj i
    rw [map_zero]
    exact (U.encode_mask S (D.model.grade_le _ (P.small _ hz))).trans e

end HaefligerThurston.FiniteSlot.Splicing
