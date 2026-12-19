import FourierGraphCoordinates
/-!
# A uniform parameter bound for all graph trees of prescribed arity
-/
noncomputable section
namespace HaefligerThurston.Fourier.Graph
open Smooth AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff

variable {ι : Type} [Fintype ι]

open AffinePlot Rapid
variable {X Y : Type} {n m k j r : ℕ} {d c ε : ℝ} {A B C : ℕ→ℝ}
  {p : Point n→Actual ι} {g : Point n→Lifts ι}
  {γ : Point m→Ω ι→Point n}

open Diagram.Bary Diagram.Grid
open scoped Classical
variable {a : List (Knob ι)} {v : Fin (m+1) → Positions ι n}

lemma bounded {v : Positions ι n} (h : ContDiff ℝ ∞ (field v)) :
    BoundedJets (field v) :=
  Tame.bounded_periodic h (fun w x => by rw [field,field,project_deck])

lemma uniform (h : ∀ w∈a, SmoothWeight w) (n r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v∈trees (Fin (n+1)) a, Size (field v) r C := by
  let S := trees (Fin (n+1)) a
  let _ : Finite (↥S) := (trees_finite a).to_subtype
  choose c hc using fun v : ↥S => bounded (tree_smooth h v.property) r
  obtain ⟨C,hC⟩ := (Set.finite_range c).exists_le
  refine ⟨max 0 C,le_max_left _ _,fun v hv => ?_⟩
  exact Gauge.resize (hc ⟨v,hv⟩) le_rfl
    ((hC _ ⟨_,rfl⟩).trans (le_max_right _ _))

def price (h : ∀ w∈a, SmoothWeight w) (n m r : ℕ) :=
  Gauge.affineCost m r (uniform h n r).choose

lemma price_nn (h : ∀ w∈a, SmoothWeight w) (n m r : ℕ) :
    0 ≤ price h n m r := Gauge.affine_nn (uniform h n r).choose_spec.1 m r

theorem parametric (h : ∀ w∈a, SmoothWeight w) (hv : ∀ j, v j ∈ trees _ a) :
    Parametric (price h n m) (graph v) := by
  let A := fun r => (uniform h n r).choose
  have he (j) : Gauge.Extension 1 A (fun _ : Point m => field (v j)) :=
    Gauge.Extension.const (tree_smooth h (hv j)) (fun r => by
      rw [one_mul];exact (uniform h n r).choose_spec.2 _ (hv j))
  have g := Gauge.Extension.barycentric (v:=fun j _ => field (v j)) he
  unfold Parametric
  simp_rw [graph_eq]
  exact g

lemma unchanged {y : Ω ι} (e : ∀ i j, v i y = v j y) (t : Point m) :
    graph v t y = coordinates (v 0 y) := by
  apply Subtype.ext
  rw [graph_eq]
  have he : (fun i => (coordinates (v i y)).val) =
      fun _ : Fin (m+1) => (coordinates (v 0 y)).val :=
    funext fun _ => by rw [e _ 0]
  rw [he,AffinePlot.mix_const]

end HaefligerThurston.Fourier.Graph
