import ChainSelect
import FourierGraphTight
import FourierGraphWindow

/-! Actor estimates for every face or degeneracy, using the same
genuine family for all of them. -/
noncomputable section
namespace HaefligerThurston.Localize
open Fourier Fourier.Graph Diagram.Grid Smooth AffinePlot AffinePlot.Sheets Rapid
open Wall Refinement Refinement.Tuples
open scoped Diagram Classical ContDiff
variable {ι I J X Y : Type} [Fintype ι] {n m k a r : ℕ} {c d ε : ℝ}
    {S : Set (Space ι)} {R : Gauge.Rates} {F : Gauge.Plots ι X}
    {g : Point n → Lifts ι} {v : Fin (n+1) → X} {A B : ℕ → ℝ}
    {y : Gauge.Tag ι} {z : Graph.Chains ι}

lemma resize_joint {u : Point n → Space ι → Space ι}
    (b : Gauge.Extension d A u) (e : d≤c) (w : ∀ r, 0≤A r) : Gauge.Extension c A u := by
  obtain ⟨f,hf,h,g⟩ := b
  exact ⟨_,hf,fun t => Gauge.resize (h t) le_rfl (mul_le_mul_of_nonneg_right e (w _)),g⟩

lemma enlarge (h : Gauge.Realizes F v S R d g) (e : d≤c) :
    Gauge.Realizes F v S R c g :=
  { h with
    variation := resize_joint h.variation e (R.ja _)
    normalized := resize_joint h.normalized e (Gauge.norm_nn ι R _) }

def actual (F : Model ι X) : Gauge.Plots ι X := (inclusion (Graph.act ι)).send F

def Moves (ε : ℝ) (R : Gauge.Rates) (S : Set (Space ι)) (d : ℝ) (F : Model ι X) :=
  ∀ m (v : Fin (m+1) → X), ∃ g,
    Gauge.Realizes (actual F) v S R d g ∧ ∀ t, torusGauge (g t) 1 ≤ ε

def Actor (ε : ℝ) (R : Gauge.Rates) (S : Set (Space ι)) (d : ℝ) (n : ℕ)
    (y : Gauge.Tag ι) :=
  ∃ F : Model ι (Fin (n+1)), Moves ε R S d F ∧
    y = Diagram.draw (actual F) (simplex (Graph.whole n))

lemma Actor.grade (h : Actor ε R S d n y) : y ∈ Diagram.grade (Graph.act ι) n := by
  obtain ⟨F,_,rfl⟩ := h
  exact Diagram.draw_grade _ (simplex_grade List.length_ofFn)

lemma Actor.resize (h : Actor ε R S d n y) (e : d≤c) : Actor ε R S c n y := by
  obtain ⟨F,c,rfl⟩ := h
  refine ⟨F,?_,rfl⟩
  intro m v
  obtain ⟨g,w,u⟩ := c m v
  exact ⟨g,enlarge w e,u⟩

variable [DecidableEq ι] [Nonempty ι] {γ : Gauge.Setup ι}

theorem certify (h : k≤γ.cutoff) (e : (γ.rates k).small ≤ ε)
    (u : γ.control.ok k F) {l : List X} (t : l.length=n+1) :
    Actor ε (γ.rates k) γ.sym γ.scale n (Diagram.draw F (simplex l)) := by
  obtain ⟨v,rfl⟩ := Gauge.list_of_length t
  obtain ⟨g,a,_⟩ := actual_tight h u v
  refine ⟨torusFamily g,?_,?_⟩
  · intro m f
    obtain ⟨w,r,b⟩ := actual_tight h u (v ∘ f)
    refine ⟨w,?_,fun t => (b t).trans e⟩
    rw [actual,recover_plot a.tracks]
    exact ⟨r.tracks,r.vertex,r.smooth,r.small,r.forward,r.reverse,r.commutes,
      r.variation,r.normalized⟩
  · rw [actual,recover_plot a.tracks,Diagram.draw_pull,induced_simplex,Graph.whole,
      Diagram.whole,List.map_ofFn,Function.comp_id]

end HaefligerThurston.Localize
