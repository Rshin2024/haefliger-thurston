import Uniform.Question
import Mathlib.Logic.Relation

/-! # The exact face quotient in the single-file question

The topology is final for all the displayed product spaces. The universal
property below allows arbitrary target spaces, without separation conditions.
-/
noncomputable section
namespace RegularityProfile.Audit

variable {N : ℕ → Type} (d : ∀ k, V (k+1) → N (k+1) → N k)

/-- One summand of the quotient appearing in the question. -/
def fatCell (k : ℕ) (z : Δ k × N k) : Quot (Face d) := Quot.mk _ ⟨k,z⟩

theorem fatCell_glue {k : ℕ} (i : V (k+1)) (t : Δ k) (a : N (k+1)) :
    fatCell d (k+1) (stdSimplex.map i.succAbove t,a) = fatCell d k (t,d k i a) :=
  Quot.sound (Face.glue i t a)

/-- Equality in the quotient is exactly a finite zigzag of the indicated faces. -/
theorem fatCell_eq_iff {k m : ℕ} (z : Δ k × N k) (w : Δ m × N m) :
    fatCell d k z = fatCell d m w ↔ Relation.EqvGen (Face d) ⟨k,z⟩ ⟨m,w⟩ :=
  ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩

theorem fatCell_ext {X : Type*} {f g : Quot (Face d) → X}
    (h : ∀ k z, f (fatCell d k z) = g (fatCell d k z)) : f = g := by
  funext x
  induction x using Quot.ind with
  | mk p => exact h p.1 p.2

variable [∀ k, TopologicalSpace (N k)]

/-- Open sets are determined on the entire product in each dimension. -/
theorem fat_isOpen_iff (s : Set (Quot (Face d))) :
    IsOpen s ↔ ∀ k, IsOpen (fatCell d k ⁻¹' s) := by
  change IsOpen (Quot.mk (Face d) ⁻¹' s) ↔ _
  exact isOpen_sigma_iff

theorem fat_isClosed_iff (s : Set (Quot (Face d))) :
    IsClosed s ↔ ∀ k, IsClosed (fatCell d k ⁻¹' s) := by
  simpa only [← isOpen_compl_iff, Set.preimage_compl] using fat_isOpen_iff d sᶜ

theorem fatCell_continuous (k : ℕ) : Continuous (fatCell d k) :=
  (continuous_quot_mk (r := Face d)).comp
    (continuous_sigmaMk («σ» := fun j => Δ j × N j) (i := k))

variable {X : Type*} [TopologicalSpace X]

theorem fat_continuous_iff (f : Quot (Face d) → X) :
    Continuous f ↔ ∀ k, Continuous (f ∘ fatCell d k) := by
  rw [(isQuotientMap_quot_mk (r := Face d)).continuous_iff]
  exact continuous_sigma_iff

def FitsFaces (u : ∀ k, C(Δ k × N k,X)) : Prop :=
  ∀ (k : ℕ) (i : V (k+1)) (t : Δ k) (a : N (k+1)),
    u (k+1) (stdSimplex.map i.succAbove t,a) = u k (t,d k i a)

private theorem respect (u : ∀ k, C(Δ k × N k,X)) (hu : FitsFaces d u)
    (p q : Pieces N) (e : Face d p q) : u p.1 p.2 = u q.1 q.2 := by
  cases e with
  | glue i t a => exact hu _ i t a

def fatDesc (u : ∀ k, C(Δ k × N k,X)) (hu : FitsFaces d u) :
    C(Quot (Face d),X) where
  toFun := Quot.lift (fun p : Pieces N => u p.1 p.2) (respect d u hu)
  continuous_toFun := (fat_continuous_iff d _).mpr fun k => (u k).continuous

theorem fatDesc_cell (u : ∀ k, C(Δ k × N k,X)) (hu : FitsFaces d u) (k : ℕ)
    (z : Δ k × N k) : fatDesc d u hu (fatCell d k z) = u k z := rfl

/-- Existence and uniqueness, with no degeneracy condition. -/
theorem fat_universal (u : ∀ k, C(Δ k × N k,X)) :
    FitsFaces d u ↔ ∃! f : C(Quot (Face d),X), ∀ k z, f (fatCell d k z) = u k z := by
  constructor
  · intro hu
    refine ⟨fatDesc d u hu, fatDesc_cell d u hu, ?_⟩
    intro g hg
    exact DFunLike.coe_injective (fatCell_ext d hg)
  · rintro ⟨f,hf,_⟩ k i t a
    rw [← hf, ← hf, fatCell_glue]

end RegularityProfile.Audit
