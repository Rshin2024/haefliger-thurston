import Range.Base
import TransportCore.PlaceAWBinary

/-! Finite spatial partitions on the unnormalized reduced chain model. -/
noncomputable section
namespace HTRange.R
open FiniteOrderTools.Placement.Linear

structure Cuts (L : Model) (A : Type) where
  keep : Set A → Model.Map L L
  all : ∀ {q} {x : L.A}, x ∈ L.grade q → (keep Set.univ).linear x = x
  empty : ∀ {q} {x : L.A}, x ∈ L.grade q → (keep ∅).linear x = 0
  inter : ∀ (S T : Set A) {q} {x : L.A}, x ∈ L.grade q →
    (keep S).linear ((keep T).linear x) = (keep (S ∩ T)).linear x

variable {L : Model} {A : Type}

def Cuts.Mixed (C : Cuts L A) (x : L.A) : Prop :=
  ∀ a : A, (C.keep {a}).linear x = 0

structure Contract (C : Cuts L A) (p : ℕ) where
  T : L.A →+ L.A
  grade : ∀ {q} {x : L.A}, x ∈ L.grade q → T x ∈ L.grade (q+1)
  commute : ∀ (S : Set A) {q} {x : L.A}, x ∈ L.grade q →
    (C.keep S).linear (T x) = T ((C.keep S).linear x)
  single : ∀ (a : A) {q} {x : L.A}, x ∈ L.grade q →
    T ((C.keep {a}).linear x) = 0
  mixedEq : ∀ {q} {x : L.A}, q ≤ p → x ∈ L.grade q → C.Mixed x →
    L.d (T x) + T (L.d x) = x

end HTRange.R
