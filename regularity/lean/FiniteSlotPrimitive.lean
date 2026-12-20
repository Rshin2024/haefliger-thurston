import FiniteSlotProjectKernel

/-!
# Local partial contractions preserving all selected observations

Only a finite label set in each degree matters. Simultaneous filling
for finite free spectators supplies the next operator, with one row
subgroup for each observation. The construction does not require
coherent choices between different finite supports.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Equations
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Set
open FreeAbelianGroup

variable {M : Model} {A : Action M} {J : Type} {n m p : ℕ} {z : M.A}
  {Q : Equations A J} {F : Faces M} {P R : M.A →+ M.A}

structure Primitive (Q : Equations A J) (F : Faces M) (p : ℕ) (P : M.A →+ M.A) : Prop where
  compact : ∀ n < p, ∀ z ∈ F.space n, z ∈ Q.compact.ker n → P z ∈ Q.compact.ker (n+1)
  formula : ∀ n < p, ∀ z ∈ F.space n, z ∈ Q.compact.ker n →
    M.d (P z) + P (M.d z) = z
  sheet : ∀ n < p, ∀ z ∈ F.space n, z ∈ Q.compact.ker n → ∀ j,
    z ∈ (Q.sheet j).ker n → P z ∈ (Q.sheet j).ker (n+1)

lemma Primitive.one (Q : Equations A J) (F : Faces M) : Q.Primitive F 1 0 := by
  constructor
  · exact fun _ _ _ _ _ => AddSubgroup.zero_mem _
  · intro n hn z _ hz
    obtain rfl : n = 0 := by omega
    rw [Q.compact.ker_zero hz,map_zero,map_zero,map_zero,add_zero]
  exact fun _ _ _ _ _ _ _ => AddSubgroup.zero_mem _

def remainder (P : M.A →+ M.A) := AddMonoidHom.id M.A - P.comp M.d

lemma Primitive.rem (h : Q.Primitive F (n+1) P) (hf : z ∈ F.space (n+1))
    (hz : z ∈ Q.compact.ker (n+1)) :
    remainder P z ∈ Q.compact.ker (n+1) ∧ M.d (remainder P z) = 0 := by
  have hd := F.down hf
  have hk := Q.compact.ker_d hz
  refine ⟨AddSubgroup.sub_mem _ hz (h.compact n (Nat.lt_succ_self _) _ hd hk),?_⟩
  have e := h.formula n (Nat.lt_succ_self _) _ hd hk
  rw [d_sq,map_zero,add_zero] at e
  rw [remainder,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,AddMonoidHom.comp_apply,map_sub,
    e,sub_self]

lemma Primitive.rem_sheet (h : Q.Primitive F (n+1) P) (hf : z ∈ F.space (n+1))
    (hz : z ∈ Q.compact.ker (n+1)) (j : J) (he : z ∈ (Q.sheet j).ker (n+1)) :
    remainder P z ∈ (Q.sheet j).ker (n+1) :=
  AddSubgroup.sub_mem _ he (h.sheet n (Nat.lt_succ_self _) _ (F.down hf)
    (Q.compact.ker_d hz) j ((Q.sheet j).ker_d he))

lemma Primitive.extend (h : Q.Primitive F (n+1) P) (hs : Q.Fills (n+1)) :
    ∃ L : M.A →+ M.A, ∀ z ∈ F.space (n+1), z ∈ Q.compact.ker (n+1) →
      L z ∈ Q.compact.ker (n+2) ∧ M.d (L z) + P (M.d z) = z ∧
      ∀ j, z ∈ (Q.sheet j).ker (n+1) → L z ∈ (Q.sheet j).ker (n+2) := by
  let e := (Q.compact.projectKer F (n+1)).comp (F.includeAt (n+1))
  let c := (remainder P).comp e
  let H := fun j => ((Q.sheet j).ker (n+1)).comap c
  have he (w) := Q.compact.projectKer_into F (F.include_space (n:=n+1) w)
  have hg (w) := h.rem (he w).2 (he w).1
  have hc : c ∈ Q.fit H (n+1) :=
    (Q.mem H).mpr ⟨fun w => (hg w).1,fun _ _ hw => hw⟩
  have hd : M.d.comp c = 0 := AddMonoidHom.ext (fun w => (hg w).2)
  obtain ⟨v,hv,dv⟩ := Q.fill H hs hc hd
  refine ⟨v.comp (F.record (n+1)),?_⟩
  intro z hf hz
  have hr : c (F.record (n+1) z) = remainder P z := by
    unfold c e
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,F.include_record hf,
      Q.compact.projectKer_id F hz]
  obtain ⟨hk,hj⟩ := (Q.mem H).mp hv
  refine ⟨hk _,?_,?_⟩
  · have q := DFunLike.congr_fun dv (F.record (n+1) z)
    rw [AddMonoidHom.comp_apply,hr,remainder,AddMonoidHom.sub_apply,
      AddMonoidHom.id_apply,AddMonoidHom.comp_apply] at q
    rw [AddMonoidHom.comp_apply,q,sub_add_cancel]
  intro j hsj
  exact hj j _ (show c (F.record (n+1) z) ∈ (Q.sheet j).ker (n+1) from
    hr.symm ▸ h.rem_sheet hf hz j hsj)

end HaefligerThurston.FiniteSlot.Equations
