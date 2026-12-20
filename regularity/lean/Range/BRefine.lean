import Range.BSplit

/-! A map of carriers in which each target piece that meets a source
image is entirely contained in it. -/
noncomputable section
namespace HTRange
open FiniteTransport

variable {n : ℕ} {U V : Set (E n)} {ι κ : Type}

structure Refines (P : Partition U ι) (Q : Partition V κ) (f : E n → E n) : Prop where
  into : Set.MapsTo f U V
  inj : Set.InjOn f U
  stable : ∀ i j, (Q.part j ∩ f '' (P.part i)).Nonempty → Q.part j ⊆ f '' (P.part i)

variable {P : Partition U ι} {Q : Partition V κ} {f : E n → E n}

def Refines.imageMask (_h : Refines P Q f) (s : Set ι) : Set κ :=
  {j | ∃ i ∈ s, (Q.part j ∩ f '' (P.part i)).Nonempty}

end HTRange
