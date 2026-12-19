import PlacePacking

/-!
# Copying an entire cycle simultaneously into the slots of a phase

The incoming fitting width depends only on the original address and
is independent of the number of copies. One passive support bound
therefore works for every copy of every label of a fixed chain.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear
open Rapid ThinArray AffinePlot Set Metric Filter Real Refinement
open Assembly.Address

variable {S : Type} {I : S → Type} {a : ∀ s, Addresses (I s)}
  {A : Weight (All I)} {L D : S → ℝ} {R : Phases a} {h : Schedule a A.val L D}
  {F P : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {n p : ℕ} {K : ℝ}

abbrev initialDomain (a : ∀ s, Addresses (I s)) (A : Weight (All I)) (F P : Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :=
  region A (F × P) (gap a)

abbrev phaseDomain (h : Schedule a A.val L D) (R : Phases a) (F P : Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :=
  region (copyWeight h R) (F × P) (phase h R).radius

def duplicate (h : Schedule a A.val L D) (R : Phases a) (F P : Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    Model.Map (family A ℝ (F × P)) (family (copyWeight h R) ℝ (F × P)) where
  f σ := Placement.replicate h R σ
  based _ := rfl
  pull _ _ := rfl

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ P] in
lemma duplicate_fits {σ : Simplex A ℝ (F × P) n} (hs : Fits (gap a) σ) :
    Fits (phase h R).radius (Placement.replicate h R σ) := fun i => hs i.source

def copyChain (h : Schedule a A.val L D) (R : Phases a) (F P : Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    Assembly.ChainMap (initialDomain a A F P).C (phaseDomain h R F P).C where
  f := (duplicate h R F P).linear
  commute _ _ _ := (duplicate h R F P).commute _
  grade _ _ hz := by
    apply map_of_span _ hz
    rintro _ ⟨x,hx,rfl⟩
    rw [Model.Map.linear_red]
    exact AddSubgroup.subset_closure ⟨_,duplicate_fits (h:=h) (R:=R) hx,rfl⟩

def occupiedSet (R : Phases a) (U : Set (All I × ℕ)) : Set (Nodes R) := Subtype.val ⁻¹' U

def restricted (h : Schedule a A.val L D) (R : Phases a) (F P : Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :=
  (phaseDomain h R F P).masks (masks _ _ _) (region_masks _ _ _)

def phaseMasks (h : Schedule a A.val L D) (R : Phases a) (F P : Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    Assembly.Masks (phaseDomain h R F P).C (All I × ℕ) where
  cut U := (restricted h R F P).cut (occupiedSet R U)
  empty := (restricted h R F P).empty
  full := (restricted h R F P).full
  meet U V := (restricted h R F P).meet (occupiedSet R U) (occupiedSet R V)

lemma phase_detect (low : Lower (copyWeight h R) ℝ (F × P) (p+1)) :
    (phaseMasks h R F P).Detect (p+1) := by
  intro U z e f
  exact region_detect (plan_window (phase_suitable h R)) low (occupiedSet R U) z e f

abbrev Fitted (h : Schedule a A.val L D) (R : Phases a) (F P : Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]
    (K : ℝ) (n : ℕ) :=
  Resident (phase h R) (copyWeight h R) F P K n

def BoundedCopies (h : Schedule a A.val L D) (K : ℝ) (σ : Simplex A ℝ (F × P) n) :=
  ∀ R : Phases a, ∃ τ : Fitted h R F P K n, τ.family = Placement.replicate h R σ

theorem simultaneous_labels (h : Schedule a A.val L D) {z : (family A ℝ (F × P)).A}
    (hz : z ∈ (initialDomain a A F P).fit n) :
    ∃ (K : ℝ) (l : List ((family A ℝ (F × P)).obj n)), 1 ≤ K ∧
      (∀ σ ∈ l, Fits (gap a) σ ∧ BoundedCopies h K σ) ∧ z ∈ span l := by
  obtain ⟨l,hl,he⟩ := span_list (M:=family A ℝ (F × P)) (n:=n) (P:=fun σ => Fits (gap a) σ) hz
  obtain ⟨L,hL,hb⟩ := list_bound l
  refine ⟨max L 1,l,le_max_right ..,?_,he⟩
  intro σ hσ
  refine ⟨hl σ hσ,?_⟩
  intro R
  refine ⟨⟨Placement.replicate h R σ,?_⟩,rfl⟩
  intro i t x hx
  obtain ⟨b,_,hl',hs⟩ := hl σ hσ i.source
  by_cases ho : x ∈ strip (F × P) b
  · apply hb σ hσ i.source t
    intro h'
    exact hx ⟨mem_closedBall_zero_iff.mpr (by rw [Real.norm_eq_abs];exact le_trans ho hl'.le),
      mem_closedBall_zero_iff.mpr (((norm_snd_le x).trans
        (mem_closedBall_zero_iff.mp h')).trans (le_max_left ..))⟩
  · exact hs t x ho

end HaefligerThurston.Placement.Linear
