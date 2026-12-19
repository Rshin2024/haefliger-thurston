import FullSlotStrip

/-!
# Ordinary scalar compact kernels and intersections of all sheet kernels
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model ordinary)
open Placement.Linear.Model Refinement FreeAbelianGroup Assembly
open ThinArray.Slit (Included into)

variable {M : Model} {A : Action M} {n p : ℕ} {J : Type}

lemma scalar_vanishes (P : Domain M.complex) (h : Subsingleton ((tensor Unit P).C.H n)) :
    Subsingleton (P.C.H n) := by
  apply (P.C.vanishes n).mpr
  intro z hz
  have hx : lift (fun _ : Unit => z) ∈ (tensor Unit P).C.cycles n := tensor_lift (fun _ => hz)
  simpa only [lift_apply_of] using tensor_bounds.mp (((tensor Unit P).C.vanishes _).mp h hx) ()

namespace Equations

def observed (Q : Equations A J) : Domain M.complex where
  fit n := Q.compact.ker n ⊓ ⨅ j, (Q.sheet j).ker n
  small _ _ h := Q.compact.ker_grade h.1
  down _ _ h := ⟨Q.compact.ker_d h.1,AddSubgroup.mem_iInf.mpr fun j =>
      (Q.sheet j).ker_d (AddSubgroup.mem_iInf.mp h.2 j)⟩

lemma all_rows (Q : Equations A J) (W : Type) :
    Q.domain (fun _ => (⊤ : AddSubgroup (FreeAbelianGroup W))) = tensor W Q.observed := by
  have e : Q.fit (fun _ => (⊤ : AddSubgroup (FreeAbelianGroup W))) = (tensor W Q.observed).fit := by
    funext k
    apply AddSubgroup.ext
    intro z
    rw [Q.mem]
    constructor
    · exact fun h w => ⟨h.1 w,AddSubgroup.mem_iInf.mpr fun j =>
        h.2 j _ (AddSubgroup.mem_top _)⟩
    exact fun h => ⟨fun w => (h w).1,fun j w _ => AddSubgroup.mem_iInf.mp (h w).2 j⟩
  exact Domain.mk.injEq _ _ _ _ _ _ |>.mpr e

lemma Fills.target {Q : Equations A J} (h : Q.Fills n) :
    Subsingleton (Q.compact.target.C.H n) := by
  apply scalar_vanishes
  rw [← zero_rows Q]
  exact h _ _

lemma Fills.observed {Q : Equations A J} (h : Q.Fills n) :
    Subsingleton (Q.observed.C.H n) := by
  apply scalar_vanishes
  rw [← all_rows]
  exact h _ _

end Equations

lemma Computes.vanish {X Y : Domain M.complex} (h : Computes X Y p) (hn : n ≤ p)
    (v : Subsingleton (Y.C.H n)) : Subsingleton (X.C.H n) :=
  @Function.Injective.subsingleton _ _ _ (h.compare n hn).1 v

end HaefligerThurston.FiniteSlot
