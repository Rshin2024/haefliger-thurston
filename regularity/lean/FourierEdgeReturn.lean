import FourierEdgeScale
/-!
# Returning the actual finite commutator word from its unit-ball chart
-/
noncomputable section
namespace HaefligerThurston.Fourier.Edge
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ} {g h : Lifts ι}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {E U V : Set (Graph.Ω ι)}

open Summation
open scoped commutatorElement
variable {J : ℕ} {P : Rapid.Estimate (Space ι) 1 J}
  {a : Block ι} {f : Rapid.Diff (Space ι)} {L : Word (Lifts ι)} {K : ℕ→ℝ}


def rescale (hρ : 0<ρ) (f : Rapid.Diff (Space ι)) : Pieces ι :=
  if h : Rapid.linearChange (dilation ι hρ) f∈localGroup ι then ⟨_,h⟩ else 1

lemma rescale_exact (e : Fits ε ρ P.outer) (h : Rapid.Inside f.val P.outer) :
    (rescale e.pos f).val=Rapid.linearChange (dilation ι e.pos) f := by
  rw [rescale,dite_eq_left (as_piece (shrink_ball e.pos h) e.outer)]

lemma exact_word (e : Fits ε ρ P.outer)
    (u : Word (Rapid.Diff (Space ι)))
    (h : ∀ t∈u, Rapid.Inside t.1.val P.outer ∧ Rapid.Inside t.2.val P.outer) :
    (val (onWord (rescale e.pos) u)).val =
      Rapid.linearChange (dilation ι e.pos) (val u) := by
  let d := (Rapid.linearChange (dilation ι e.pos)).toMonoidHom
  have p : onWord (localGroup ι).subtype (onWord (rescale e.pos) u)=onWord d u := by
    rw [onWord,onWord,onWord,List.map_map]
    exact List.map_congr_left fun _ a =>
      Prod.ext (rescale_exact e (h _ a).1) (rescale_exact e (h _ a).2)
  have w := congrArg val p
  rw [val_map,val_map] at w
  exact w

def input (ι : Type) [Fintype ι] (hρ : 0<ρ) (A : ℕ→ℝ) (r : ℕ) :=
  Rapid.linearCost (dilation ι hρ).symm r*A r

def result (P : Rapid.Estimate (Space ι) 1 J) (hρ : 0<ρ) (A : ℕ→ℝ) (r : ℕ) :=
  Rapid.linearCost (dilation ι hρ) r * (P.C r + P.C r * input ι hρ A (P.index r))

lemma input_nn (ι : Type) [Fintype ι] (hρ : 0<ρ) (ha : NN A) :
    NN (input ι hρ A) :=
  fun _ => mul_nonneg (Rapid.linearCost_nn ..) (ha _)

lemma result_nn (P : Rapid.Estimate (Space ι) 1 J) (hρ : 0<ρ) (ha : NN A) :
    NN (result P hρ A) :=
  fun r => mul_nonneg (Rapid.linearCost_nn ..)
    (add_nonneg (P.positive.2.2 r).2.le (mul_nonneg (P.positive.2.2 r).2.le
      (input_nn _ hρ ha _)))

def test (K A : ℕ→ℝ) (δ : ℝ) (V : Set (Graph.Ω ι)) (g : Lifts ι) :=
  Fixed V g ∧ ∀ r, δ ≤ K r → torusGauge g r ≤ δ*A r

def accepts (K A : ℕ→ℝ) (δ : ℝ) (V : Set (Graph.Ω ι)) (L : Word (Lifts ι)) :=
  ∀ t∈L, test K A δ V t.1 ∧ test K A δ V t.2

lemma back (e : Fits ε ρ P.outer) (hg : Local ρ d A E a) (m : Margin ε E V)
    (h : Rapid.Inside f.val P.outer)
    (u : ∀ r, δ≤P.cut r →
      Rapid.gauge f r ≤ δ*(P.C r + P.C r*input ι e.pos A (P.index r))) :
    test P.cut (result P e.pos A) δ V (insert a.1 (rescale e.pos f)) := by
  have t := rescale_exact e h
  constructor
  · apply hg.factors e m
    rw [t]
    exact shrink_ball e.pos h
  intro r hr
  apply (insert_gauge _ _ _).trans
  rw [t]
  exact (Rapid.linear_gauge _ _ _).trans
    ((mul_le_mul_of_nonneg_left (u r hr) (Rapid.linearCost_nn _ _)).trans_eq
      (by unfold result;ring))


end HaefligerThurston.Fourier.Edge
