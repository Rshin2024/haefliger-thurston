import ChainFaces

/-! Exterior transport under the diagonal action of any certified actor. -/
noncomputable section
namespace HaefligerThurston.Localize
open Fourier Fourier.Graph Diagram.Grid Smooth AffinePlot AffinePlot.Sheets Rapid
open Wall Refinement Refinement.Tuples
open scoped Diagram Classical ContDiff
variable {ι I J X Y : Type} [Fintype ι] {n m k a r : ℕ} {c d ε : ℝ}
    {S : Set (Space ι)} {R : Gauge.Rates} {F : Gauge.Plots ι X}
    {g : Point n → Lifts ι} {v : Fin (n+1) → X} {A B : ℕ → ℝ}
    {y : Gauge.Tag ι} {z : Graph.Chains ι}

variable {E V : Set (Graph.Ω ι)}
    {U T : Model ι (Fin (n+1))}

variable {G : Model ι X}

def Allows (ε : ℝ) (E V : Set (Graph.Ω ι)) :=
  ∀ g : Actual ι, Close g ε → ∀ x∈V, (g⁻¹).val x ∈ E

lemma acts_proj {g : Point m → Lifts ι} {v : Fin (m+1)→X}
    (b : Gauge.Realizes (actual G) v S R d g) :
    ∀ t, (torus ι).ρ (g t) = sample G v t := by
  intro t
  apply Graph.injective
  exact tracks_value b.tracks _

def products (G : Model ι X) (F : Model ι Y) (v : Fin (m+1) → X × Y) :=
  (G.join F).pull v

lemma samples (G : Model ι X) (F : Model ι Y) (v : Fin (m+1) → X × Y) :
    sample (products G F v) id =
      fun t => sample G (Prod.fst ∘ v) t * sample F (Prod.snd ∘ v) t := rfl

variable [DecidableEq ι]
theorem combined (a : Moves ε R S d G) (u : Good E d A U T) (e : Suitable d A)
    (j : Allows ε E V) (f : Fin (m+1) → X × Fin (n+1)) :
    Good V d (actionCost ι R (faceCost A m) m) (products G U f) (products G T f) := by
  obtain ⟨g,w,t⟩ := a m (Prod.fst ∘ f)
  have v := good_pull u e (Prod.snd ∘ f)
  have s := acts_proj w
  have r := face_nn e.cost m
  constructor
  · rw [samples]
    exact act_color w s v.left r e.positive e.unit
  · rw [samples]
    exact act_color w s v.right r e.positive e.unit
  · rw [samples,samples]
    exact v.same.action _ (fun x hx t' => j _ ⟨g t',s t',t t'⟩ x hx)

omit [DecidableEq ι] in
lemma actual_join (G : Model ι X) (F : Model ι Y) :
    actual (G.join F) = (actual G).join (actual F) := Diagram.Morph.join _ _ _

omit [DecidableEq ι] in
lemma act_pair (G : Model ι X) (U T : Model ι Y) (x : Normal X) (y : Normal Y) :
    (Diagram.vertical (Graph.act ι)).act (Diagram.draw (actual G) x)
      (mark (Graph.act ι) U T y) =
      mark (Graph.act ι) (G.join U) (G.join T) (pair x y) := by
  have w (F : Model ι Y) :
      (Diagram.vertical (Graph.act ι)).act (Diagram.draw (actual G) x) (Diagram.trace (actual F) y) =
      Diagram.trace (actual (G.join F)) (pair x y) := by
    rw [actual_join]
    change Diagram.orbit _ ((Diagram.Morph.self _).apply _ * _) = _
    rw [Diagram.Morph.self_apply,Diagram.times];rfl
  exact (map_sub _ _ _).trans (congrArg₂ (fun a b => a-b) (w U) (w T))

end HaefligerThurston.Localize
