import ColorTriangle

/-! The parameter triangle u(s)v(t) on 0≤s≤t≤1, normalized at
parameter zero. Its two old edges have no chosen lifts in common. -/
noncomputable section
namespace HaefligerThurston.Sheets.Triangle
open Smooth Fourier Fourier.Graph Fourier.Graph.Color AffinePlot
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι κ Λ X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A B : ℕ → ℝ} {d ε : ℝ} {E U V : Set (Graph.Ω ι)}
    {F H : Palette ι κ (Fin (n+1))} {f g : Paint ι 1}
    {z : Cycle ι κ} {y : Bundle ι}

def blend (x b : Point 1 → Actual ι) (t : Point 2) :=
  let s := bary Edge.rightAxis t
  let r := bary Edge.leftAxis t
  (x s * (b s)⁻¹) * b r

lemma upper (x b : Point 1 → Actual ι) : blend x b ∘ Edge.side 1 2 =
    fun t => x t * (b t)⁻¹ * b (corner 1) := by
  funext t
  dsimp only [Function.comp_apply,blend]
  rw [Edge.along,Edge.along]
  change x (bary ![corner 0,corner 1] t) * (b (bary ![corner 0,corner 1] t))⁻¹ *
    b (bary ![corner 1,corner 1] t) = _
  rw [Edge.full,Edge.again]

lemma middle (x b : Point 1 → Actual ι) : blend x b ∘ Edge.side 0 2 = x := by
  funext t
  dsimp only [Function.comp_apply,blend]
  rw [Edge.along,Edge.along]
  change x (bary ![corner 0,corner 1] t) * (b (bary ![corner 0,corner 1] t))⁻¹ *
    b (bary ![corner 0,corner 1] t) = _
  rw [Edge.full,inv_mul_cancel_right]

lemma lower {x b : Point 1 → Actual ι} (e : x (corner 0)=b (corner 0)) :
    blend x b ∘ Edge.side 0 1 = b := by
  funext t
  dsimp only [Function.comp_apply,blend]
  rw [Edge.along,Edge.along]
  change x (bary ![corner 0,corner 0] t) * (b (bary ![corner 0,corner 0] t))⁻¹ *
    b (bary ![corner 0,corner 1] t) = _
  rw [Edge.again,Edge.full,e,mul_inv_cancel,one_mul]

theorem boundary (x b : κ → Point 1 → Actual ι) (e : ∀ i, x i (corner 0) = b i (corner 0)) :
    Diagram.face _ (item fun i => blend (x i) (b i)) =
      item (fun i t => x i t * (b i t)⁻¹) - item x + item b := by
  rw [faces]
  simp only [upper,middle,fun i => lower (e i)]
  rw [move (fun i t => x i t * (b i t)⁻¹) (fun i => b i (corner 1))]

end HaefligerThurston.Sheets.Triangle
