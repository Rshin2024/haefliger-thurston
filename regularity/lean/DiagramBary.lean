import Mathlib.Analysis.Convex.StdSimplex

/-! Atomic probability combinations on any set. Operations on
their evaluation functionals have definitional functor laws. -/
noncomputable section
namespace HaefligerThurston.Diagram
variable {X Y Z V : Type} {n m k : ℕ}


@[ext] structure Bary (X : Type) where
  eval : (X → ℝ) → ℝ
  finite : ∃ (n : ℕ) (v : Fin n → X) (t : stdSimplex ℝ (Fin n)),
    ∀ f, eval f = ∑ i, t.val i * f (v i)

namespace Bary

def ofWeights {n : ℕ} (v : Fin n → X) (t : stdSimplex ℝ (Fin n)) : Bary X where
  eval f := ∑ i, t.val i * f (v i)
  finite := ⟨n,v,t,fun _ => rfl⟩

def atPoint (x : X) : Bary X where
  eval f := f x
  finite := ⟨1,fun _ => x,stdSimplex.vertex 0,by intro f;simp [Pi.single_apply]⟩

def map (f : X → Y) (t : Bary X) : Bary Y where
  eval g := t.eval (g ∘ f)
  finite := by
    obtain ⟨n,v,u,a⟩ := t.finite
    exact ⟨n,f ∘ v,u,fun g => a (g ∘ f)⟩

@[simp] lemma map_id (t : Bary X) : t.map id = t := rfl

@[simp] lemma map_map (f : X → Y) (g : Y → Z) (t : Bary X) :
    (t.map f).map g = t.map (g ∘ f) := rfl

@[simp] lemma map_point (f : X → Y) (x : X) : (atPoint x).map f = atPoint (f x) := rfl

lemma by_weights (t : Bary X) :
    ∃ (n : ℕ) (v : Fin n → X) (w : stdSimplex ℝ (Fin n)), t = ofWeights v w := by
  obtain ⟨n,v,w,e⟩ := t.finite
  exact ⟨n,v,w,Bary.ext (funext e)⟩

lemma constant (t : Bary X) (a : ℝ) : t.eval (fun _ => a) = a := by
  obtain ⟨n,v,w,rfl⟩ := t.by_weights
  dsimp only [ofWeights]
  rw [←Finset.sum_mul,w.property.2,one_mul]

@[simp] lemma map_const (t : Bary X) (a : Y) :
    t.map (fun _ => a) = atPoint a :=
  Bary.ext (funext fun f => t.constant (f a))

end Bary
end HaefligerThurston.Diagram
