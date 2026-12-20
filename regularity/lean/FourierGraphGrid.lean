import FourierGraphRender
/-!
# Exactness and every derivative bound on finite mesh and prism plots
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

def evaluation (ι : Type) [Fintype ι] : Evaluation (Ω ι) (Actual ι) :=
  ⟨eval,Graph.constant,Graph.right⟩

def remap (f : Fin (n+1)→X) (v : Fin (m+1)→Positions ι n) :=
  fun i => change (Ω ι) f (v i)

lemma graph_average (f : Fin (n+1)→X) (v : Fin (m+1)→Positions ι n)
    (t : Point m) (x : Ω ι) :
    Diagram.Grid.average (ofWeights (remap f v) t) x =
    ofWeights f (graph v t x) :=
  (congrArg (Diagram.Bary.map f) (restore (Diagram.Grid.average (ofWeights v t) x))).symm

lemma value (F : Model ι X) (f : Fin (n+1)→X) (v : Fin (m+1)→Positions ι n) :
    sample ((evaluation ι).substitute F) (remap f v) = result (sample F f) (graph v) := by
  funext t
  change eval (fun x => F.value (Diagram.Grid.average (ofWeights (remap f v) t) x)) = _
  simp_rw [graph_average]
  rfl

variable [Nonempty ι] {F : Model ι X} {f : Fin (n+1)→X}

structure Applied (d : ℝ) (C : ℕ→ℝ) (F : Model ι X)
    (v : Fin (m+1)→Parameter (Ω ι) X) : Prop where
  exact : ∀ t : Point m, Fits (fun x => F.value (Diagram.Grid.average (ofWeights v t) x))
    (sample ((evaluation ι).substitute F) v t)
  smooth : Smooth d C (normalizeAt (sample ((evaluation ι).substitute F) v))

theorem apply (h : ∀ w∈a, SmoothWeight w) (hv : ∀ j, v j∈trees _ a)
    (u : Smooth d A (normalizeAt (sample F f))) (ready : Ready d A (price h n m)) :
    Applied d (output A (price h n m)) F (remap f v) := by
  obtain ⟨e,q⟩ := ready.transfer (parametric h hv) u
  constructor
  · intro t
    rw [value]
    simp_rw [graph_average]
    exact e t
  · rw [value];exact q

omit [Nonempty ι] in
lemma Applied.fixed {w : Fin (m+1)→Parameter (Ω ι) X}
    (u : Applied d C F w) {x : Ω ι} (h : ∀ i j, w i x = w j x) (t : Point m) :
    (normalizeAt (sample ((evaluation ι).substitute F) w) t).val x=x := by
  let p := sample ((evaluation ι).substitute F) w
  have e (t : Point m) : Diagram.Grid.average (ofWeights w t) x=w 0 x := by
    apply Diagram.Bary.ext
    funext f
    change ∑ i, t.val i*(w i x).eval f = _
    simp only [show ∀ i, w i x = w 0 x from fun _ => h _ _,←Finset.sum_mul,weights,one_mul]
  have inv (t : Point m) : ((p t)⁻¹).val x = ((F.value (w 0 x))⁻¹).val x := by
    have z := u.exact t x
    dsimp only at z
    rw [e] at z;exact z
  change (p t).val (((p (corner 0))⁻¹).val x) = x
  rw [inv,←inv t]
  exact (p t).val.apply_symm_apply x

end HaefligerThurston.Fourier.Graph
