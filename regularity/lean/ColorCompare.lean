import ColorBounds

/-! Comparing one triangle color to a fixed exterior representative. -/
noncomputable section
namespace HaefligerThurston.Sheets.Triangle
open Smooth Fourier Fourier.Graph Fourier.Graph.Color AffinePlot
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι κ Λ X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A B : ℕ → ℝ} {d ε : ℝ} {E U V : Set (Graph.Ω ι)}
    {F H : Palette ι κ (Fin (n+1))} {f g : Paint ι 1}
    {z : Cycle ι κ} {y : Bundle ι}
open AffinePlot.Sheets

lemma compare {x b : Point 1 → Actual ι} (a : Ready ε d A)
    (m : Edge.Margin ε E V) (p : Graph.Smooth d A (normalizeAt x))
    (q : Graph.Smooth d A (normalizeAt b)) (s : Same E x b) :
    let u := blend (normalizeAt x) (normalizeAt b)
    Graph.Smooth d (triangleCost A) (normalizeAt u) ∧
      Same V u (b ∘ bary Edge.leftAxis) ∧
      Tower.Light.Resident V d (smallCost A) 1 (Edge.item (part x b)) := by
  obtain ⟨f,h,u⟩ := p
  obtain ⟨g,w,v⟩ := q
  have c := v.inverse a.bound a.low a.unit (a.close.trans (by norm_num))
  have r : Graph.Controlled d (Edge.normalCost A) (Edge.ratio f g) :=
    u.mul c (ThinArray.Slit.Analysis.fee_nn a.bound) a.unit
  have fixed := Edge.ratio_fixed h w s a.close u v a.tiny
  have t := Edge.joined_bound v r a.bound a.low a.unit
  have k := Edge.joined_same v a.tiny a.pos m fixed
  have z : Edge.view (g ∘ bary Edge.leftAxis) =
      fun y => (b ∘ bary Edge.leftAxis) y * (b (corner 0))⁻¹ := by
    funext y
    exact w _
  rw [z] at k
  dsimp only
  rw [blend_view h w,part_view h w]
  refine ⟨Edge.normalize t (Edge.joined_nn a.bound) a.low a.unit a.joined,?_,?_⟩
  · have q := k.right 1 (b (corner 0))
    simpa only [mul_one,inv_mul_cancel_right] using q
  · have g' (t) : Edge.Fixed V (Edge.ratio f g t) :=
      fun x hx => fixed t _ ((Edge.core_margin m).includes (by linarith [a.pos]) hx)
    exact Edge.Solo.own r g' (Edge.normal_nn a.bound) a.low a.unit a.product

lemma normalized_same {x b : Point n → Actual ι} (s : Same E x b) :
    Same E (normalizeAt x) (normalizeAt b) := s.right _ _

lemma lower_common {x b : Point 1 → Actual ι} (a : Same E x b) :
    Same E (x ∘ bary Edge.leftAxis) (b ∘ bary Edge.leftAxis) :=
  a.pull _

end HaefligerThurston.Sheets.Triangle
