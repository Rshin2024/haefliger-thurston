import FiniteSlotImage

/-!
# The compact finite-slot comparison subcomplex
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Assembly Set
open Placement.Linear (Model ordinary)
open Placement.Linear.Model Refinement
open ThinArray.Slit (imageDomain Included)

variable {M : Model} {I W E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U V : Set E} {n p : ℕ}

def anchor (M : Model) (U : Set E) : Map (Interior.space U) (slots E M) where
  f x := (x.val,M.base _)
  based _ := rfl
  pull _ u := Prod.ext rfl (M.base_pull u).symm

lemma anchor_inj (M : Model) (U : Set E) : Function.Injective (anchor M U).linear :=
  linear_injective _ (fun _ _ _ h => Subtype.ext (congrArg Prod.fst h))

def core (W : Type) (M : Model) (U : Set E) : Domain (columns W (slots E M)) :=
  imageDomain (push W (anchor M U))

lemma anchor_incl (M : Model) (e : U ⊆ V) (z : (Interior.space U).A) :
    (anchor M U).linear z = (anchor M V).linear ((Interior.incl e).linear z) := by
  apply on_gen (g:=(anchor M V).linear.comp (Interior.incl e).linear)
  intro k x
  rw [AddMonoidHom.comp_apply,Map.linear_gen,Map.linear_gen,Map.linear_gen]
  rfl

lemma core_included (e : U ⊆ V) : Included (core W M U) (core W M V) := by
  rintro n _ ⟨x,hx,rfl⟩
  refine ⟨_,(push W (Interior.incl e)).grade n _ hx,?_⟩
  exact AddMonoidHom.ext (fun w => (anchor_incl M e (x w)).symm)

lemma core_iff {z : Col W (slots E M)} :
    z ∈ (core W M U).fit n ↔
    (∀ w, z w ∈ (slots E M).grade n) ∧ ∀ w,
      z w ∈ span (slots E M) n (fun x => Inner U x.1 ∧ x.2 = M.base n) := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨fun w => (anchor M U).grade (hx w),?_⟩
    intro w
    apply map_of_span (f:=(anchor M U).linear) _ ((Interior.space U).grade_le _ (hx w))
    rintro _ ⟨u,rfl⟩
    rw [Map.linear_gen]
    exact span_gen (M:=slots E M) (P:=fun y => Inner U y.1 ∧ y.2 = M.base n)
      ⟨u.property,rfl⟩
  rintro ⟨h,hp⟩
  have e (i : W) := lift_on_span (anchor M U) (h (FreeAbelianGroup.of i))
    (hp (FreeAbelianGroup.of i)) (fun x hx => ⟨⟨_,hx.1⟩,Prod.ext rfl hx.2.symm⟩)
  choose v hv he using e
  refine ⟨FreeAbelianGroup.lift v,fun w => on_columns (z:=FreeAbelianGroup.lift v)
    (D:=(Interior.space U).grade n) (fun i => by rw [FreeAbelianGroup.lift_apply_of];exact hv i) w,?_⟩
  apply FreeAbelianGroup.lift_ext
  intro i
  change (anchor M U).linear (FreeAbelianGroup.lift v _) = _
  rw [FreeAbelianGroup.lift_apply_of]
  exact he i

variable [Finite I] [FiniteDimensional ℝ E]

lemma core_computes {U V : Rooms I E} (e : ∀ i, U.cell i ⊆ V.cell i)
    (low : Basis.AcyclicBelow (ordinary E).complex p) :
    Computes (core W M U.total) (core W M V.total) p := by
  have k : U.total ⊆ V.total := iUnion_mono e
  refine Computes.image (push W (Interior.incl k)) (push W (anchor M V.total))
    (push W (anchor M U.total)) (push_injective W (anchor_inj _ _))
    (push_injective W (anchor_inj _ _))
    (fun z => AddMonoidHom.ext (fun w => anchor_incl M k (z w))) ?_
  intro n hn
  apply push_bijective
  cases n with
  | zero =>
    have he (X : Model) : Subsingleton (X.complex.H 0) := by
      apply (X.complex.vanishes _).mpr
      intro x hx
      have h : x ∈ X.grade 0 := hx.1
      rw [grade_zero,AddSubgroup.mem_bot] at h
      rw [h]
      exact AddSubgroup.zero_mem _
    exact ⟨fun _ _ _ => (he _).elim _ _,fun _ => ⟨0,(he _).elim _ _⟩⟩
  | succ n => exact Rooms.inclusion e (fun i a b => low i a (b.trans_le hn)) k

end HaefligerThurston.FiniteSlot
