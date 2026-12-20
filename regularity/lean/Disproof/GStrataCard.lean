import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Data.Rat.Encodable

/-! # Counting continuous maps by observations on open domains

On a countable basis, record whether an observation is defined on the
whole basic open. Wherever it is, record the continuous map restricted
to that fixed basic open. No separation assumption on the ambient
space or on the space of edge labels is used.
-/
noncomputable section
namespace HTNegative.Reverse
open Cardinal TopologicalSpace

/-- A second countable Hausdorff target admits a countable code for
continuous maps from any second countable source. -/
theorem t2_card (X Y : Type) [TopologicalSpace X] [SecondCountableTopology X]
    [TopologicalSpace Y] [SecondCountableTopology Y] [T2Space Y] :
    #(C(X,Y)) ≤ #(ℕ → Bool) := by
  classical
  obtain ⟨B,hB⟩ := exists_seq_basis X
  obtain ⟨D,hD⟩ := exists_seq_basis Y
  obtain ⟨e,he⟩ := exists_surjective_nat (ℕ × ℕ)
  let bits (f : C(X,Y)) (p : ℕ × ℕ) : Bool := decide (B p.1 ⊆ f ⁻¹' D p.2)
  refine mk_le_of_injective (f := fun f => bits f ∘ e) ?_
  intro f g h
  apply ContinuousMap.ext
  intro x
  by_contra hne
  obtain ⟨U,V,hU,_,hf,hg,hd⟩ := t2_separation hne
  obtain ⟨_,⟨j,rfl⟩,hj,hjU⟩ := hD.exists_subset_of_mem_open hf hU
  have ho := (hD.isOpen (Set.mem_range_self j)).preimage f.continuous
  obtain ⟨_,⟨i,rfl⟩,hi,hij⟩ := hB.exists_subset_of_mem_open (a := x) hj ho
  obtain ⟨n,hn⟩ := he (i,j)
  have hb : bits f (e n) = bits g (e n) := congrFun h n
  rw [hn] at hb
  have hsub : B i ⊆ g ⁻¹' D j := by simpa [bits,hij] using hb
  exact Set.disjoint_left.mp hd (hjU (hsub hi)) hg

/-- Code both the open domain of a partial observation and its values
there, even when the target is not Hausdorff. -/
private theorem observation_code {X Z Y : Type}
    [TopologicalSpace X] [SecondCountableTopology X]
    [TopologicalSpace Z] [TopologicalSpace Y]
    (U : Set Z) (ho : IsOpen U) (read : Z → Y) (hr : ContinuousOn read U)
    (small : ∀ (T : Type) [TopologicalSpace T] [SecondCountableTopology T],
      #(C(T,Y)) ≤ #(ℕ → Bool)) :
    ∃ code : C(X,Z) → ℕ → Bool, ∀ f g, code f = code g → ∀ x,
      (f x ∈ U ↔ g x ∈ U) ∧ (f x ∈ U → read (f x) = read (g x)) := by
  classical
  obtain ⟨B,hB⟩ := exists_seq_basis X
  let enc (i : ℕ) : C(↥(B i),Y) ↪ (ℕ → Bool) :=
    Classical.choice ((le_def _ _).mp (small ↥(B i)))
  let live (f : C(X,Z)) (i : ℕ) := B i ⊆ f ⁻¹' U
  let val (f : C(X,Z)) (i : ℕ) (hi : live f i) : C(↥(B i),Y) :=
    ⟨fun x => read (f x), hr.comp_continuous (f.continuous.comp continuous_subtype_val)
      (fun x => hi x.property)⟩
  let bits (f : C(X,Z)) (i : ℕ) : Option ℕ → Bool
    | none => decide (live f i)
    | some j => if hi : live f i then enc i (val f i hi) j else false
  obtain ⟨e,he⟩ := exists_surjective_nat (ℕ × Option ℕ)
  refine ⟨fun f n => bits f (e n).1 (e n).2, ?_⟩
  intro f g h x
  have eq (i : ℕ) (j : Option ℕ) : bits f i j = bits g i j := by
    obtain ⟨n,hn⟩ := he (i,j)
    simpa only [hn] using congrFun h n
  have same (i : ℕ) : live f i ↔ live g i := by
    simpa [bits] using eq i none
  have localize (a : C(X,Z)) (ha : a x ∈ U) : ∃ i, x ∈ B i ∧ live a i := by
    obtain ⟨_,⟨i,rfl⟩,hx,hi⟩ := hB.exists_subset_of_mem_open (a := x) ha
      (ho.preimage a.continuous)
    exact ⟨i,hx,hi⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro hf
    obtain ⟨i,hx,hi⟩ := localize f hf
    exact (same i).mp hi hx
  · intro hg
    obtain ⟨i,hx,hi⟩ := localize g hg
    exact (same i).mpr hi hx
  · intro hf
    obtain ⟨i,hx,hi⟩ := localize f hf
    have hj := (same i).mp hi
    have hv : val f i hi = val g i hj := by
      apply (enc i).injective
      funext j
      simpa [bits,hi,hj] using eq i (some j)
    exact ContinuousMap.congr_fun hv ⟨x,hx⟩

/-- Rational cuts, their widths and the edges between live cuts
determine a map into the realization. -/
theorem cuts_card {X Z Y : Type} [TopologicalSpace X] [SecondCountableTopology X]
    [TopologicalSpace Z] [TopologicalSpace Y]
    (U : ℚ → Set Z) (ho : ∀ i, IsOpen (U i)) (width : ℚ → Z → ℝ × ℝ)
    (edge : ℚ → ℚ → Z → Y) (hw : ∀ i, ContinuousOn (width i) (U i))
    (he : ∀ i j, ContinuousOn (edge i j) (U i ∩ U j))
    (sep : ∀ z w, (∀ i, z ∈ U i ↔ w ∈ U i) →
      (∀ i, z ∈ U i → width i z = width i w) →
      (∀ i j, z ∈ U i → z ∈ U j → edge i j z = edge i j w) → z = w)
    (small : ∀ (T : Type) [TopologicalSpace T] [SecondCountableTopology T],
      #(C(T,Y)) ≤ #(ℕ → Bool)) :
    #(C(X,Z)) ≤ #(ℕ → Bool) := by
  choose W hW using fun i => observation_code (X := X) (U i) (ho i) (width i) (hw i)
    (fun T _ _ => t2_card T (ℝ × ℝ))
  choose E hE using fun i j => observation_code (X := X) (U i ∩ U j) ((ho i).inter (ho j))
    (edge i j) (he i j) small
  let bits (f : C(X,Z)) : ℚ × Option ℚ × ℕ → Bool
    | (i,none,n) => W i f n
    | (i,some j,n) => E i j f n
  obtain ⟨a,ha⟩ := exists_surjective_nat (ℚ × Option ℚ × ℕ)
  refine mk_le_of_injective (f := fun f => bits f ∘ a) ?_
  intro f g h
  have eq (p : ℚ × Option ℚ × ℕ) : bits f p = bits g p := by
    obtain ⟨n,rfl⟩ := ha p
    exact congrFun h n
  apply ContinuousMap.ext
  intro x
  have w (i : ℚ) := hW i f g (funext fun n => eq (i,none,n)) x
  apply sep _ _ (fun i => (w i).1) (fun i => (w i).2)
  intro i j hi hj
  exact (hE i j f g (funext fun n => eq (i,some j,n)) x).2 ⟨hi,hj⟩

end HTNegative.Reverse
