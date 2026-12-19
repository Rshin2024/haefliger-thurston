import FiniteSlotExterior
import PlaceAWBinary

/-!
# The simplicial inner--outer product with spectators
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model Binary)
open Placement.Linear.Model Refinement
open AffinePlot (Point corner bary)

structure Product (M N L : Model) extends Binary M N L where
  proj₁ : ∀ {n} (x : M.obj n) (y : N.obj n), first.f (mix.pair x y) = x
  proj₂ : ∀ {n} (x : M.obj n) (y : N.obj n), second.f (mix.pair x y) = y

variable {M N L : Model} {A : Action M} {C : Action N} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {U S : Set E} {n : ℕ}

def factor (M N : Model) : Product M N (both M N) where
  mix := ⟨fun x y => (x,y),fun _ => rfl,fun _ _ _ => rfl⟩
  first := ⟨Prod.fst,fun _ => rfl,fun _ _ => rfl⟩
  second := ⟨Prod.snd,fun _ => rfl,fun _ _ => rfl⟩
  reconstruct _ := rfl
  proj₁ _ _ := rfl
  proj₂ _ _ := rfl

def swap (F : Product M N L) : Product N M L where
  mix := ⟨fun x y => F.mix.pair y x,F.mix.based,fun x y f => F.mix.natural y x f⟩
  first := F.second
  second := F.first
  reconstruct x := F.reconstruct x
  proj₁ x y := F.proj₂ y x
  proj₂ x y := F.proj₁ y x

namespace Exterior

variable (D : Exterior U)

def gluing (M : Model) :
    Placement.Linear.Pairing (innerRegion U).model (both D.outer.model M) (both D.gapped.model M) where
  pair x y := (⟨_,D.put x.property y.1.property⟩,y.2)
  based _ := Prod.ext (Subtype.ext (Plot.ext (fun _ => one_mul _))) rfl
  natural x y v := Prod.ext (Subtype.ext (join_pull x.property y.1.property.2 (corner ∘ v))) rfl

variable [FiniteDimensional ℝ E]

def product (hu : IsOpen U) (M : Model) :
    Product (innerRegion U).model (both D.outer.model M) (both D.gapped.model M) where
  mix := D.gluing M
  first := {
    f x := ⟨_,x.1.property.2.inner hu⟩
    based := by
      intro n
      apply Subtype.ext
      apply Plot.ext
      intro t
      apply Equiv.ext
      intro z
      by_cases hz : z ∈ U
      · exact ((inner_base U).gap.first_in hu t hz)
      exact ((inner_base U).gap.first_out hu t hz)
    pull x v := Subtype.ext (x.1.property.2.first_pull hu (corner ∘ v)) }
  second := {
    f x := (⟨_,D.remove hu x.1.property⟩,x.2)
    based := by
      intro n
      refine Prod.ext (Subtype.ext (Plot.ext ?_)) rfl
      intro t
      apply Equiv.ext
      intro z
      by_cases hz : z ∈ U
      · exact ((inner_base U).gap.outer hu t z hz)
      exact ((inner_base U).gap.second_out hu t hz)
    pull x v := Prod.ext (Subtype.ext (x.1.property.2.second_pull hu (corner ∘ v))) rfl }
  reconstruct x := Prod.ext (Subtype.ext (x.1.property.2.reconstruct hu)) rfl
  proj₁ x y := Subtype.ext (Gap.first_join x.property y.1.property.2 hu)
  proj₂ x y := Prod.ext (Subtype.ext (Gap.second_join x.property y.1.property.2 hu)) rfl

omit [FiniteDimensional ℝ E] in
lemma glue_mark (T : Test A) (x y : (innerRegion U).model.obj n)
    (a b : (both D.outer.model M).obj n) :
    ((D.gapped.limit (see Uᶜ)).product T).same
      ((D.gluing M).pair x a) ((D.gluing M).pair y b) ↔
    ((Test.exactly D.outer.action).product T).same a b := by
  change (Look Uᶜ (join x.val a.1.val) (join y.val b.1.val) ∧ T.same a.2 b.2) ↔
    a.1 = b.1 ∧ T.same a.2 b.2
  rw [join_exterior x.property a.1.property.2 y.property b.1.property.2,Subtype.val_inj]

omit [FiniteDimensional ℝ E] in
lemma glue_sheet (hu : IsOpen U) (he : U ⊆ S) (T : Test A) (x y : (innerRegion U).model.obj n)
    (a b : (both D.outer.model M).obj n) :
    ((D.gapped.limit (see S)).product T).same
      ((D.gluing M).pair x a) ((D.gluing M).pair y b) ↔
    x = y ∧ ((D.outer.limit (see S)).product T).same a b := by
  change (Look S (join x.val a.1.val) (join y.val b.1.val) ∧ T.same a.2 b.2) ↔
    x = y ∧ Look S a.1.val b.1.val ∧ T.same a.2 b.2
  rw [join_sheet hu he x.property a.1.property.2 y.property b.1.property.2,Subtype.val_inj,
    and_assoc]

end Exterior
end HaefligerThurston.FiniteSlot
