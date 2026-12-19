import FiniteSlotPreserve

/-!
# Simultaneous finite fragmentation, including arbitrary spectator rows

The finite set of labels can be taken to contain every column in a given
finite collection. Assertions below hold on its integral span, not merely
for a basis, and simultaneously for every applicable test.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Refinement.Tuples
open Diagram.Grid Trees Filter

variable {n m j k : ℕ} {M : Model}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : List (Weight E)} (A : Action M)
  {B : Type} [Fintype B] [Nonempty B] (s : Selectors E B)

structure Fragmentation (V : AddSubgroup (slots E M).A) (n k : ℕ) : Prop where
  level : V ≤ (slots E M).block n
  gap : ∀ z ∈ V, ∀ i, Trees.part A s i k z ∈ span (slots E M) n
    (fun x => ∀ t, ∀ y ∈ s.region i, x.1.val t y = y)
  interval : ∀ z ∈ V, Trees.hom A s k z ∈ (slots E M).block (n+1)
  commute : ∀ z ∈ V, (slots E M).d (fragment A s k z) = fragment A s k ((slots E M).d z)
  formula : ∀ z ∈ V, (slots E M).d (Trees.hom A s k z) + Trees.hom A s k ((slots E M).d z) =
    z - ∑ i, Trees.part A s i k z
  kernel : ∀ T : Law A s.weights, ∀ z ∈ V, z ∈ T.kernel n →
    Trees.hom A s k z ∈ T.kernel (n+1) ∧ ∀ i, Trees.part A s i k z ∈ T.kernel n
  labels : ∀ T : Condition A s.weights, ∀ z ∈ V, z ∈ T.validSpan n →
    Trees.hom A s k z ∈ T.validSpan (n+1) ∧ ∀ i, Trees.part A s i k z ∈ T.validSpan n

theorem Frame.result {F : Set ((slots E M).obj (n+1))}
    (h : Frame s.weights F k (n+2)) (c : n+1 < Fintype.card B) :
    Fragmentation A s (span (slots E M) (n+1) (· ∈ F)) (n+1) k := by
  refine ⟨span_le _,fun _ hz i => part_gap A s i k c (span_le _ hz),
    fun _ hz => hom_block A s k (span_le _ hz),
    fun _ hz => (Trees.identity A s (span_le _ hz) (h.ready A hz)).1,?_,
    fun T _ hz e => T.preserve h c hz e,fun T _ hz e => T.preserve h c hz e⟩
  intro z hz
  rw [Trees.sum]
  exact (Trees.identity A s (span_le _ hz) (h.ready A hz)).2

variable [FiniteDimensional ℝ E]

theorem fragment_span (h : ∀ w ∈ s.weights, Good w) (c : n+1 < Fintype.card B)
    {F : Set ((slots E M).obj (n+1))} (hf : F.Finite) :
    ∀ᶠ k : ℕ in atTop, Fragmentation A s (span (slots E M) (n+1) (· ∈ F)) (n+1) k := by
  filter_upwards [frame h hf (n+2)] with k hk
  exact Frame.result A s hk c

theorem fragment_chain (h : ∀ w ∈ s.weights, Good w) (c : n+1 < Fintype.card B)
    {z : (slots E M).A} (hz : z ∈ (slots E M).block (n+1)) :
    ∃ V : AddSubgroup (slots E M).A, z ∈ V ∧
      ∀ᶠ k : ℕ in atTop, Fragmentation A s V (n+1) k := by
  obtain ⟨F,hF,e⟩ := block_finite hz
  exact ⟨_,e,fragment_span A s h c hF⟩

end HaefligerThurston.FiniteSlot
