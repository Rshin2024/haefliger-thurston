import FiniteSlotRadial
import FiniteSlotVanish

/-!
# Compact labels in any open region embed in the ordinary plot model
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Rapid Set Metric
open Placement.Linear (Model ordinary)
open Placement.Linear.Model Refinement
open AffinePlot (Point corner)

variable {M N : Model} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n m : ℕ} {U V : Set E}

lemma linear_injective (F : Map M N) (h : ∀ n, Function.Injective (F.f (n:=n))) :
    Function.Injective F.linear := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z e
  exact ThinArray.Slit.descend_zero F (AddMonoidHom.id _)
    (fun k _ _ he => congrArg gen (h k he)) e

lemma lift_on_span (F : Map M N) {z : N.A} {P : N.obj n → Prop}
    (h : z ∈ N.grade n) (hz : z ∈ span N n P) (e : ∀ x, P x → ∃ y, F.f y = x) :
    ∃ v ∈ M.grade n, F.linear v = z := by
  have hv : N.clean z ∈ (M.grade n).map F.linear := by
    apply map_of_span _ hz
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,rfl⟩ := e _ hx
    exact ⟨red y,red_mem y,by rw [Map.linear_red,clean_gen]⟩
  rw [clean_grade h] at hv
  exact hv

namespace Interior

abbrev space (U : Set E) := (innerRegion U).model

def incl (e : U ⊆ V) : Map (space U) (space V) where
  f x := ⟨x.val,Inner.mono x.property e⟩
  based _ := rfl
  pull _ _ := rfl

lemma incl_inj (e : U ⊆ V) : Function.Injective (incl e).linear :=
  linear_injective _ (fun n _ _ h => Subtype.ext (congrArg (fun x : (space V).obj n => x.val) h))

variable [FiniteDimensional ℝ E]

lemma of_injective : Function.Injective (ofCompact (E:=E) (n:=n)) :=
  fun _ _ h => AffinePlot.Plot.ext (fun t =>
    Subtype.ext (congrArg (fun x => x.val t) h))

lemma lift (x : (space U).obj n) : ∃ y : AffinePlot.Plot E n, ofCompact y = x.val := by
  obtain ⟨K,hk,_,e⟩ := x.property
  obtain ⟨R,hR⟩ := hk.isBounded.subset_closedBall (0:E)
  exact ordinary_of_valid (x:=x.val) (r:=R)
    (fun t z hz => e t z (fun he => hz.not_ge (mem_closedBall_zero_iff.mp (hR he))))

def read (U : Set E) : Map (space U) (ordinary E) where
  f x := (lift x).choose
  based n := by
    apply of_injective
    rw [(lift _).choose_spec]
    exact Plot.ext (fun t => (congrArg Subtype.val (ThinArray.constant_value t)).symm)
  pull x f := by
    apply of_injective
    rw [(lift _).choose_spec]
    change x.val.pull (corner ∘ f) = (ofCompact (lift x).choose).pull (corner ∘ f)
    rw [(lift x).choose_spec]

lemma read_spec (x : (space U).obj n) : ofCompact ((read U).f x) = x.val := (lift x).choose_spec

lemma read_inj (U : Set E) : Function.Injective (read U).linear := by
  apply linear_injective
  intro n x y e
  apply Subtype.ext
  exact (read_spec x).symm.trans ((congrArg ofCompact e).trans (read_spec y))

lemma read_incl (e : U ⊆ V) (z : (space U).A) :
    (read V).linear ((incl e).linear z) = (read U).linear z := by
  apply on_gen (f:=(read V).linear.comp (incl e).linear)
  intro k x
  rw [AddMonoidHom.comp_apply,Map.linear_gen,Map.linear_gen,Map.linear_gen]
  exact congrArg gen (of_injective ((read_spec _).trans (read_spec _).symm))

end Interior
end HaefligerThurston.FiniteSlot
