import Range.Base

/-! Fixed changes of coordinates on open subsets. -/
noncomputable section
namespace HTRange
open FiniteTransport

structure OpenEquiv {n : ℕ} (r : ℕ) (U V : Set (E n)) where
  f : E n → E n
  g : E n → E n
  source : IsOpen U
  target : IsOpen V
  left : Set.LeftInvOn g f U
  right : Set.RightInvOn g f V
  into : Set.MapsTo f U V
  back : Set.MapsTo g V U
  reg : ContDiffOn ℝ r f U
  invreg : ContDiffOn ℝ r g V

variable {n r : ℕ} {U V : Set (E n)}

def OpenEquiv.symm (F : OpenEquiv r U V) : OpenEquiv r V U :=
  ⟨F.g,F.f,F.target,F.source,F.right,F.left,F.back,F.into,F.invreg,F.reg⟩

theorem OpenEquiv.inj (F : OpenEquiv r U V) : Set.InjOn F.f U := F.left.injOn

@[simp] theorem OpenEquiv.symm_symm (F : OpenEquiv r U V) : F.symm.symm = F := rfl
end HTRange
