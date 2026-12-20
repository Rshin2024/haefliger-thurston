import Range.SReadLabel
import Range.MModel
import Range.QInput
import Range.TCell
import Range.CFaceZero
import Range.PFace

/-! # Simultaneous reads of a finite integral input over the shape system -/
noncomputable section
namespace HTRange.S
open FiniteOrderTools.Placement.Linear
open FiniteTransport

variable {n r p B k : ℕ} {M : Marks}

abbrev Seeds (n r p : ℕ) (M : Marks) := (Y n r M Set.univ).C p

structure Bundle (g : Grid p n (r-1) B) (z : Seeds n r p M) where
  u : ∀ {k : ℕ} (s : Cell p B k), z.support → YObj n r M (g.K s.val.slots) k
  places : ∀ {k : ℕ} (s : Cell p B k) (x : z.support),
    g.Places s.val.slots (fun a => readAt B s.V x.val a.val) (u s x)

namespace Bundle
variable {g : Grid p n (r-1) B} {z : Seeds n r p M} (b : Bundle g z)

def label (s : Cell p B k) : (Z n r M (g.K s.val.slots)).A :=
  ∑ x ∈ z.support.attach, z x.val •
    Model.red (M := Z n r M (g.K s.val.slots)) (n := k) (b.u s x).cls

theorem label_grade (s : Cell p B k) :
    b.label s ∈ (Z n r M (g.K s.val.slots)).grade k :=
  AddSubgroup.sum_mem _ fun _ _ => AddSubgroup.zsmul_mem _ (Model.red_mem _) _

end Bundle
end HTRange.S
