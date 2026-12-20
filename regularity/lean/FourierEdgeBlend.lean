import FourierEdgeBounds
/-!
# Affine interpolation in the periodic lift group and the right-factor law
-/
noncomputable section
namespace HaefligerThurston.Fourier.Edge
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ} {g h : Lifts ι}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {E U V : Set (Graph.Ω ι)}

variable {p q : Point n→Actual ι} {u v : Point n→Lifts ι}
  {x y z : Graph.Chains ι}



def blend (v : Fin (n+1)→Lifts ι) (t : Point n) :=
  if h : ∃ g, action g=Gauge.linear v t then h.choose else 1

lemma blend_eq {a : Fin (n+1)→Lifts ι} {t : Point n} (h : action g=Gauge.linear a t) :
    blend a t=g := by
  have e : ∃ g, action g=Gauge.linear a t := ⟨g,h⟩
  rw [blend,dite_eq_left e]
  exact action_injective _ (e.choose_spec.trans h.symm)

lemma same (g : Lifts ι) (t : Point n) : blend (fun _ => g) t=g :=
  blend_eq (funext fun _ => (mix_const _ t).symm)

lemma corner_blend (a : Fin (n+1)→Lifts ι) (i : Fin (n+1)) :
    blend a (corner i)=a i := blend_eq (funext fun x =>
      (mix_corner (fun j => action (a j) x) i).symm)

def mixCost (n : ℕ) (A : ℕ→ℝ) (r : ℕ) := Gauge.affineCost n r (A r)

lemma mix_nn (n : ℕ) (ha : NN A) : NN (mixCost n A) :=
  fun _ => Gauge.affine_nn (ha _) _ _

variable [Nonempty ι] {a : Fin (n+1)→Lifts ι}
    {y : Fin (n+1)→Point n→Lifts ι}

lemma action_blend (h : ∀ i, torusGauge (a i) 1≤1/2) (t : Point n) :
    action (blend a t)=Gauge.linear a t := by
  obtain ⟨g,w⟩ := Gauge.blend t h
  rw [blend_eq w,w]

lemma right (h : ∀ i, torusGauge (a i) 1≤1/2) (g : Lifts ι) (t : Point n) :
    blend (fun i => a i*g) t = blend a t*g := by
  apply blend_eq
  rw [action_mul,action_blend h]
  rfl

lemma pull (h : ∀ i, torusGauge (a i) 1≤1/2) (f : Fin (m+1)→Fin (n+1)) (t : Point m) :
    blend a (bary (corner ∘ f) t)=blend (a ∘ f) t := by
  apply action_injective ι
  rw [action_blend h,action_blend (a:=a ∘ f) (fun i => h (f i))]
  funext x
  rw [Gauge.linear,mix_bary,Gauge.linear]
  exact congrArg (fun b : Fin (m+1)→Space ι => mix b t.val)
    (funext fun i => mix_corner (fun j => action (a j) x) (f i))

lemma fixed (h : ∀ i, torusGauge (a i) 1≤1/2) (e : ∀ i, Fixed E (a i)) (t : Point n) :
    Fixed E (blend a t) := by
  intro x hx
  rw [action_blend h,Gauge.linear]
  simp only [fun i => e i x hx,mix_const]

lemma controlled_blend (b : ∀ i, Graph.Controlled d A (y i)) (h : d*A 1≤1/2) :
    Graph.Controlled d (mixCost n A) (fun t => blend (fun i => y i t) t) := by
  have u (t : Point n) (i) := ((b i).slice t 1).trans h
  unfold Graph.Controlled
  have w (t : Point n) :
      displacement (blend (fun i => y i t) t) =
        fun x => mix (fun i => displacement (y i t) x) t.val := by
    rw [displacement,action_blend (u t),Gauge.linear_formula]
  simp_rw [w]
  exact Gauge.Extension.barycentric (v:=fun i t => displacement (y i t)) b

lemma affine_control (b : ∀ i, Bound d A (a i)) (h : d*A 1≤1/2) :
    Graph.Controlled d (mixCost n A) (blend a) :=
  controlled_blend (y:=fun i _ => a i) (fun i => (b i).const _) h


end HaefligerThurston.Fourier.Edge
