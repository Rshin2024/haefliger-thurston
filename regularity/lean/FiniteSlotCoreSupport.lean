import FiniteSlotCoreGap

/-!
# Choosing the additional compact set outside which to fragment a filling
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Set Assembly
open Placement.Linear (Model)
open Placement.Linear.Model Refinement FreeAbelianGroup
open Diagram.Grid Trees

variable {M : Model} {A : Action M} {E J W I : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U K : Set E} {n k : ℕ} {P : M.obj n → Prop}
  {z : Col W (slots E M)}

lemma finite_in_span [Finite W] {z : Col W M} (h : ∀ w, z w ∈ span M n P) :
    ∃ F : Set (M.obj n), F.Finite ∧ (∀ x ∈ F, P x) ∧ ∀ w, z w ∈ span M n (· ∈ F) := by
  choose G hg he hv using fun i => span_finite (h (of i))
  refine ⟨_,finite_iUnion hg,?_,on_columns fun i =>
    span_mono (fun _ h => mem_iUnion.mpr ⟨i,h⟩) (hv i)⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact he i _ hi

def pinned (K : Set E) (x : (slots E M).obj n) :=
  (∀ t, ∀ z ∉ K, x.1.val t z = z) ∧ x.2 = M.base n

lemma uniform_core [Finite W] (h : z ∈ (core W M U).fit n) :
    ∃ K : Set E, IsCompact K ∧ K ⊆ U ∧ ∀ w,
      z w ∈ span (slots E M) n (pinned K) := by
  obtain ⟨F,hF,hx,hv⟩ := finite_in_span (core_iff.mp h).2
  have : Finite F := hF.to_subtype
  choose K hk he hp using fun x : F => (hx x.val x.property).1
  refine ⟨_,isCompact_iUnion hk,iUnion_subset he,?_⟩
  intro w
  apply span_mono _ (hv w)
  intro x e
  exact ⟨fun t z hz => hp ⟨x,e⟩ t z (fun f => hz (mem_iUnion.mpr ⟨_,f⟩)),(hx x e).2⟩

def Condition.pinned (A : Action M) (a : List (Weight E)) (K : Set E) : Condition A a where
  holds x := FiniteSlot.pinned K x
  sample := by
    intro n m x e r
    refine ⟨(Condition.fixes A a Kᶜ).sample e.1 r,?_⟩
    change A.sample x.2 r = _
    rw [e.2,A.based]
  apply := by
    intro n m x v hv hx e
    refine ⟨(Condition.fixes A a Kᶜ).apply hv hx e.1,?_⟩
    change A.sample x.2 (fun i => Trees.simplex (v i 0)) = _
    rw [e.2,A.based]

variable {B : Type} [Fintype B] [Nonempty B] {s : Selectors E B}

lemma Fragmentation.core_hom {V : AddSubgroup (slots E M).A}
    (h : Fragmentation A s V n k) (hk : IsCompact K) (e : K ⊆ U)
    (hv : ∀ w, z w ∈ V) (hp : ∀ w, z w ∈ span (slots E M) n (pinned K))
    (hd : ∀ w, z w ∈ (System.drop A E).ker n) :
    (Trees.hom A s k).comp z ∈ (core W M U).fit (n+1) := by
  apply core_iff.mpr
  refine ⟨fun w => (System.drop A E).ker_grade
    (h.kernel (System.dropLaw A s.weights) _ (hv w) (hd w)).1,?_⟩
  intro w
  have g := (h.labels (Condition.pinned A s.weights K) _ (hv w) (hp w)).1
  exact span_mono (M:=slots E M) (P:=pinned K)
    (fun _ hx => ⟨⟨_,hk,e,hx.1⟩,hx.2⟩) g

end HaefligerThurston.FiniteSlot
