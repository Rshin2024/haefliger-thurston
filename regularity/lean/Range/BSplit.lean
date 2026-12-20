import Range.Base

/-! Compact carriers, clopen pieces and finite partitions. -/
noncomputable section
namespace HTRange
open FiniteTransport

variable {n : ℕ}

structure Split (U W : Set (E n)) : Prop where
  sub : W ⊆ U
  clopen : IsClopen (Subtype.val ⁻¹' W : Set U)

structure Partition (U : Set (E n)) (ι : Type) where
  part : ι → Set (E n)
  split : ∀ i, Split U (part i)
  pair : Pairwise (fun i j => Disjoint (part i) (part j))
  cover : ∀ x ∈ U, ∃ i, x ∈ part i

variable {U : Set (E n)} {ι : Type}

def Partition.region (P : Partition U ι) (s : Set ι) :=
  ⋃ i ∈ s, P.part i

def Partition.Realized (P : Partition U ι) : Prop :=
  ∀ i, (P.part i).Nonempty

def BallLike (r : ℕ) (U : Set (E n)) : Prop :=
  IsOpen U ∧ ∃ (c : E n) (R : ℝ) (F G : E n → E n), 0 < R ∧
    Set.MapsTo F (Metric.ball c R) U ∧ Set.MapsTo G U (Metric.ball c R) ∧
    Set.LeftInvOn G F (Metric.ball c R) ∧ Set.RightInvOn G F U ∧
    ContDiffOn ℝ r F (Metric.ball c R) ∧ ContDiffOn ℝ r G U

def BallUnion (r : ℕ) (U : Set (E n)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (V : ι → Set (E n)),
     (∀ i, BallLike r (V i)) ∧ Pairwise (fun i j => Disjoint (V i) (V j)) ∧ U = ⋃ i, V i

end HTRange
