import FiniteSlotSelectors

/-!
# Compactly marked differences and common finite supports
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Set
open ThinArray.Slit (pairs)
open AffinePlot (Point corner bary)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n m : ℕ} {K U V S : Set E} {x y a b : Plot E n} {z : E}

def Marked (U : Set E) (x y : Plot E n) :=
  ∃ K : Set E, IsCompact K ∧ K ⊆ U ∧ Look Kᶜ x y

lemma Look.mono (h : Look V x y) (e : U ⊆ V) : Look U x y :=
  fun z hz => h z (e hz)

lemma Look.pull (h : Look V x y) (r : Fin (m+1) → Point n) : Look V (x.pull r) (y.pull r) :=
  fun z hz => sample_align (h z hz) r

lemma Marked.equiv (U : Set E) : Equivalence (Marked (n:=n) U) := by
  constructor
  · exact fun _ => ⟨∅,isCompact_empty,empty_subset _,(Look.equiv _).refl _⟩
  · rintro _ _ ⟨K,hk,e,h⟩
    exact ⟨K,hk,e,(Look.equiv _).symm h⟩
  rintro _ _ _ ⟨K,hk,e,h⟩ ⟨L,hl,d,k⟩
  exact ⟨_,hk.union hl,union_subset e d,fun z hz =>
    (h z (fun u => hz (Or.inl u))).trans (k z (fun u => hz (Or.inr u)))⟩

def mark (U : Set E) : Test (slotAction E) where
  same := Marked U
  equiv _ := Marked.equiv _
  sample := by
    rintro n m x y ⟨K,hk,e,h⟩ r
    exact ⟨K,hk,e,h.pull r⟩

lemma marked_base : Marked U x Plot.base ↔ Inner U x := by
  constructor
  · rintro ⟨K,hk,e,h⟩
    exact ⟨K,hk,e,fun t z hz => fixed_of_align (h _ hz) t⟩
  rintro ⟨K,hk,e,h⟩
  have ho : Outer Kᶜ x := h
  exact ⟨K,hk,e,fun z hz => ho.align (hk.isClosed.isOpen_compl.mem_nhds hz)⟩

lemma Marked.mono (h : Marked U x y) (e : U ⊆ V) : Marked V x y := by
  obtain ⟨K,hk,he,h⟩ := h
  exact ⟨K,hk,he.trans e,h⟩

lemma common {I : Type} {F : Set I} (hf : F.Finite) (x : I → Plot E n) (U : Set E) :
    ∃ K : Set E, IsCompact K ∧ K ⊆ U ∧ ∀ i ∈ F, ∀ j ∈ F,
      Marked U (x i) (x j) → Look Kᶜ (x i) (x j) := by
  classical
  have h (p : I × I) : ∃ K : Set E, IsCompact K ∧ K ⊆ U ∧
      (Marked U (x p.1) (x p.2) → Look Kᶜ (x p.1) (x p.2)) := by
    by_cases he : Marked U (x p.1) (x p.2)
    · obtain ⟨K,hk,e,h⟩ := he
      exact ⟨K,hk,e,fun _ => h⟩
    exact ⟨∅,isCompact_empty,empty_subset _,fun h => (he h).elim⟩
  choose L hl hs e using h
  let T := (F ×ˢ F : Set (I × I))
  have : Finite T := (hf.prod hf).to_subtype
  let K := ⋃ p : T, L p.val
  refine ⟨K,isCompact_iUnion (fun p => hl p.val),iUnion_subset (fun p => hs p.val),?_⟩
  intro i hi j hj he
  let p : T := ⟨(i,j),hi,hj⟩
  exact (e p.val he).mono (compl_subset_compl.mpr (subset_iUnion (fun p : T => L p.val) p))

variable {M : Model} {A : Action M} {F : Set ((slots E M).obj n)}
  {u : (slots E M).A}

lemma supported_pairs (T : Test A) (hf : F.Finite) (U : Set E) :
    ∃ K : Set E, IsCompact K ∧ K ⊆ U ∧ ∀ z ∈ span (slots E M) n (· ∈ F),
      z ∈ ((mark U).product T).ker n → z ∈ ((see Kᶜ).product T).ker n := by
  obtain ⟨K,hk,e,h⟩ := common hf Prod.fst U
  refine ⟨K,hk,e,?_⟩
  intro z hz he
  have p := restrict_pairs (((mark U).product T).equiv n) hz he
  exact pair_mono (fun x y hx => ⟨h x hx.1 y hx.2.1 hx.2.2.1,hx.2.2.2⟩) p

lemma supported_larger (T : Test A) (e : K ⊆ U) (h : u ∈ ((see Kᶜ).product T).ker n) :
    u ∈ ((see Uᶜ).product T).ker n :=
  pair_mono (M:=slots E M) (R:=((see Kᶜ).product T).same)
    (S:=((see Uᶜ).product T).same) (fun _ _ he =>
      ⟨Look.mono he.1 (compl_subset_compl.mpr e),he.2⟩) h

lemma supported_mark (T : Test A) (hk : IsCompact K) (e : K ⊆ U)
    (h : u ∈ ((see Kᶜ).product T).ker n) : u ∈ ((mark U).product T).ker n :=
  pair_mono (M:=slots E M) (R:=((see Kᶜ).product T).same)
    (S:=((mark U).product T).same) (fun _ _ he => ⟨⟨K,hk,e,he.1⟩,he.2⟩) h

end HaefligerThurston.FiniteSlot
