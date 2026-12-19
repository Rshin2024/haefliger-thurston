import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# A finite integral filling question for smooth transports

The fiber dimension is n. A transport over a simplex specifies the
motion between every pair of parameter points. Chains are finite
integer combinations of these transports. The alternating sum below
retains all simplices, including degenerate ones.
-/
noncomputable section
namespace IndependentTransport
open scoped ContDiff

abbrev Fiber (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Ambient (d : ℕ) := Fin (d + 1) → ℝ
abbrev Point (d : ℕ) := ↥(stdSimplex ℝ (Fin (d + 1)))
abbrev Family (n d : ℕ) := Point d → Point d → Fiber n → Fiber n

variable {n d : ℕ}

/-- For each starting point a, evaluation at the endpoint and spatial
variable extends smoothly to an open neighborhood of each point,
including at the corners of the parameter simplex. -/
def SmoothAtCorners (T : Family n d) : Prop :=
  ∀ (a b : Point d) (x : Fiber n),
    ∃ U : Set (Ambient d × Fiber n), IsOpen U ∧ (b.val, x) ∈ U ∧
      ∃ F : Ambient d × Fiber n → Fiber n,
        ContDiffOn ℝ ∞ F U ∧
        ∀ (t : Point d) (z : Fiber n), (t.val, z) ∈ U → T a t z = F (t.val, z)

/-- T a b transports from a to b. The two transport identities imply
that the map in the reverse direction is its inverse. One closed
ball works for all pairs of points of the simplex. -/
def Admissible (T : Family n d) : Prop :=
  (∀ a, T a a = id) ∧
  (∀ a b c, T b c ∘ T a b = T a c) ∧
  (∃ R : ℝ, 0 < R ∧ ∀ a b, Set.EqOn (T a b) id (Metric.closedBall 0 R)ᶜ) ∧
  SmoothAtCorners T

abbrev Transport (n d : ℕ) := {T : Family n d // Admissible T}
abbrev Chain (n d : ℕ) := Transport n d →₀ ℤ

/-- Insert a zero in position i. The old coordinate j occupies i.succAbove j. -/
def insert (i : Fin (d + 2)) : Ambient d →ₗ[ℝ] Ambient (d + 1) where
  toFun t := i.insertNth (α := fun _ => ℝ) 0 t
  map_add' s t := by
    funext j
    cases j using Fin.succAboveCases i <;> simp
  map_smul' r t := by
    funext j
    cases j using Fin.succAboveCases i <;> simp

lemma insert_zero (i : Fin (d + 2)) (u : Ambient d) : insert i u i = 0 := by
  change i.insertNth (α := fun _ => ℝ) 0 u i = _
  rw [Fin.insertNth_apply_same]

lemma insert_other (i : Fin (d + 2)) (u : Ambient d) (j : Fin (d + 1)) :
    insert i u (i.succAbove j) = u j := by
  change i.insertNth (α := fun _ => ℝ) 0 u (i.succAbove j) = _
  rw [Fin.insertNth_apply_succAbove]

def inclusion (i : Fin (d + 2)) (u : Point d) : Point (d + 1) := by
  refine ⟨insert i u.val, ?_, ?_⟩
  · intro j
    cases j using Fin.succAboveCases i
    · exact le_of_eq (insert_zero i _).symm
    · rw [insert_other]
      exact u.property.1 _
  · rw [Fin.sum_univ_succAbove _ i, insert_zero, zero_add]
    simp only [insert_other, u.property.2]

/-- Pull back the local open sets and their extensions by the same
linear insertion on the ambient parameter coordinates. -/
lemma admissible_on_face (i : Fin (d + 2)) {T : Family n (d + 1)} (h : Admissible T) :
    Admissible (fun a b => T (inclusion i a) (inclusion i b)) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨fun a => h₁ _, fun a b c => h₂ _ _ _, ?_, ?_⟩
  · obtain ⟨R, hR, h⟩ := h₃
    exact ⟨R, hR, fun a b => h _ _⟩
  · intro a b x
    let j : Ambient d × Fiber n → Ambient (d + 1) × Fiber n :=
      fun p => (insert i p.1, p.2)
    have hj : ContDiff ℝ ∞ j :=
      ((insert i).toContinuousLinearMap.contDiff.comp contDiff_fst).prodMk contDiff_snd
    obtain ⟨U, hU, hb, F, hF, e⟩ := h₄ (inclusion i a) (inclusion i b) x
    exact ⟨j ⁻¹' U, hU.preimage hj.continuous, hb, F ∘ j,
      hF.comp hj.contDiffOn (Set.mapsTo_preimage j U), fun t z h => e (inclusion i t) z h⟩

/-- Restrict both endpoints to the face omitting vertex i. -/
def face (i : Fin (d + 2)) (T : Transport n (d + 1)) : Transport n d :=
  ⟨fun a b => T.val (inclusion i a) (inclusion i b), admissible_on_face i T.property⟩

/-- The integral alternating sum of all d + 2 face maps. -/
def boundary (d : ℕ) : Chain n (d + 1) →ₗ[ℤ] Chain n d :=
  ∑ i : Fin (d + 2), (-1 : ℤ) ^ i.val • Finsupp.lmapDomain ℤ ℤ (face (n := n) i)

lemma boundary_generator (T : Transport n (d + 1)) :
    boundary d (Finsupp.single T 1) =
      ∑ i : Fin (d + 2), (-1 : ℤ) ^ i.val • Finsupp.single (face i T) 1 := by
  simp only [boundary, LinearMap.sum_apply, LinearMap.smul_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- In each positive degree d + 1 through the fiber dimension n, does
every finite integral cycle bound a finite integral chain? -/
def Question : Prop :=
  ∀ n d : ℕ, d + 1 ≤ n → ∀ z : Chain n (d + 1),
    boundary d z = 0 → ∃ b : Chain n (d + 2), boundary (d + 1) b = z

end IndependentTransport
