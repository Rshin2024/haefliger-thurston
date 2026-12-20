import DiagramMean
import AffinePlotDescend

/-! A finite barycentric combination has a point intrinsic to the
functional that appears in every presentation. -/
noncomputable section
namespace HaefligerThurston.Diagram
open Smooth AffinePlot.Sheets Prefix.Phase
variable {ι X : Type} [Fintype ι] {n : ℕ}
open scoped Classical

namespace Bary

def present (t : Bary X) (x : X) := t.eval (fun y => if y=x then 1 else 0) ≠ 0

lemma occurs (t : Bary X) : ∃ x, t.present x := by
  obtain ⟨n,v,w,rfl⟩ := t.by_weights
  have u : ∃ i, 0 < w.val i := by
    by_contra! e
    have t := Finset.sum_nonpos (s:=Finset.univ) (fun i _ => e i)
    rw [w.property.2] at t; exact one_pos.not_ge t
  obtain ⟨i,f⟩ := u
  refine ⟨v i,ne_of_gt ?_⟩
  change 0 < ∑ j, w.val j * (if v j=v i then 1 else 0)
  apply Finset.sum_pos'
  · intro j _
    have := w.property.1 j
    split <;> simp [*]
  · exact ⟨i,Finset.mem_univ _,by simpa using f⟩

def site (t : Bary X) := t.occurs.choose

lemma in_range (t : Bary X) (v : Fin n → X) (w : stdSimplex ℝ (Fin n))
    (e : t = ofWeights v w) : ∃ i, v i = t.site := by
  have g : t.present t.site := t.occurs.choose_spec
  by_contra! h
  apply g
  conv_lhs => lhs;rw [e]
  simp [ofWeights,h]

def average (t : Bary X) (f : X → Space ι) :=
  WithLp.toLp 2 (fun i => t.eval (fun x => f x i))

omit [Fintype ι] in
lemma average_point (x : X) (f : X → Space ι) : (atPoint x).average f = f x := rfl

omit [Fintype ι] in
lemma average_weights (v : Fin n → X) (w : stdSimplex ℝ (Fin n)) (f : X → Space ι) :
    (ofWeights v w).average f = ∑ i, w.val i • f (v i) := by
  ext i
  dsimp only [average,ofWeights]
  let p : Space ι →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) i
  change _ = p (∑ i, w.val i • f (v i))
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]
  rfl

end Bary
end HaefligerThurston.Diagram
