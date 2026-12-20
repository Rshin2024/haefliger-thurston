import FullSlotVanish

/-!
# Compact labels and the full kernel of a compact observation
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Set Filter FreeAbelianGroup Assembly
open ThinArray.Slit (Included)

variable {M N : Model} {A : Action M} {C : Action N} {J W : Type} {n : ℕ}
  {z : M.A}

namespace Test

variable (T : Test A)

def active : Sector A where
  fits x := T.same x (M.base _)
  base _ := (T.equiv _).refl _
  sample := by
    intro n m x h v
    have e := T.sample h v
    rwa [A.based] at e

def source : Domain M.complex where
  fit n := M.grade n ⊓ span M n T.active.fits
  small _ := inf_le_left
  down _ _ h := ⟨d_grade h.1,span_d T.active h.2⟩

def target : Domain M.complex where
  fit := T.ker
  small _ _ h := T.ker_grade h
  down _ _ h := T.ker_d h

lemma source_red {x : M.obj n} (h : T.same x (M.base _)) : red x ∈ T.source.fit n :=
  ⟨red_mem _,AddSubgroup.sub_mem _ (span_gen (P:=T.active.fits) h)
    (span_gen (P:=T.active.fits) (T.active.base n))⟩

lemma source_span : T.source.fit n = AddSubgroup.closure
    {z | ∃ x : M.obj n, T.same x (M.base _) ∧ z = red x} := by
  apply le_antisymm
  · intro z hz
    have he := clean_grade (show z ∈ M.grade n from hz.1)
    rw [← he]
    apply map_of_span _ (show z ∈ span M n T.active.fits from hz.2)
    rintro _ ⟨x,hx,rfl⟩
    rw [clean_gen]
    exact AddSubgroup.subset_closure ⟨x,hx,rfl⟩
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨x,hx,rfl⟩
  exact T.source_red hx

lemma included : Included T.source T.target := by
  intro n
  rw [T.source_span]
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨x,hx,rfl⟩
  exact pair_gen (R:=T.same) hx

lemma map_source (R : Test C) (F : Map M N)
    (e : ∀ x : M.obj n, T.same x (M.base _) → R.same (F.f x) (N.base _))
    (h : z ∈ T.source.fit n) : F.linear z ∈ R.source.fit n := by
  rw [T.source_span] at h
  apply map_of_span _ h
  rintro _ ⟨x,hx,rfl⟩
  rw [Map.linear_red]
  exact R.source_red (e _ hx)

end Test

def tensor (W : Type) (Y : Domain M.complex) : Domain (columns W M) where
  fit n := allIn W (Y.fit n)
  small n _ h w := Y.small n (h w)
  down n _ h w := Y.down n _ (h w)

def zeroRows (J W : Type) := fun _ : J => (⊥ : AddSubgroup (FreeAbelianGroup W))

lemma zero_rows (Q : Equations A J) :
    Q.domain (zeroRows J W) = tensor W Q.compact.target := by
  have e : Q.fit (zeroRows J W) = (tensor W Q.compact.target).fit := by
    funext n
    apply le_antisymm (fun _ h => h.1)
    intro z hz
    refine (Q.mem _).mpr ⟨hz,?_⟩
    intro j w hw
    rw [AddSubgroup.mem_bot.mp hw,map_zero]
    exact AddSubgroup.zero_mem _
  exact Domain.mk.injEq _ _ _ _ _ _ |>.mpr e

end HaefligerThurston.FiniteSlot
