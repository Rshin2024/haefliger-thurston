import Pair.WBase

/-! Scalar observations of a spatial cell ensemble. -/
noncomputable section
namespace HTPair
open MeasureTheory

variable {d : Shape} {n : ℕ}

def near (n k : ℕ) (x y : E d) : ℝ :=
  max 0 (1 - band n k * dist x y / ((n:ℝ)+1))

abbrev Mask (d : Shape) := ℕ → E d → Freq d → ℝ

namespace Grid

def read (G : Grid d n) (z : Cell d n → Tone d) (i : Fin d.p)
    (g : D d) (W : Mask d) (x : E d) : ℝ :=
  ∑ q, G.amp * G.bump q (g x) * (z q).eval i (g x) * W (z q).band x (z q).q

def gram (G : Grid d n) (z : Cell d n → Tone d) (i j : Fin d.p)
    (g h : D d) (W V : Mask d) : ℝ :=
  ∫ x, G.read z i g W x * G.read z j h V x

def weak (G : Grid d n) (z : Cell d n → Tone d) (i : Fin d.p)
    (g : D d) (W : Mask d) (w : Scalar d) : ℝ :=
  ∫ x, w x * G.read z i g W x

def pulse (G : Grid d n) (q : Cell d n) (t : Tone d) (i : Fin d.p)
    (g : D d) (W : Mask d) (x : E d) : ℝ :=
  G.amp * G.bump q (g x) * t.eval i (g x) * W t.band x t.q

def meanGram (G : Grid d n) {Ω : Type} [Fintype Ω] (u : Fin n → Ω → Tone d)
    (i j : Fin d.p) (g h : D d) (W V : Mask d) (x : E d) : ℝ :=
  ∑ q, avg (fun k : Fin n => avg (fun b =>
    G.pulse q (u k b) i g W x * G.pulse q (u k b) j h V x))

end Grid
end HTPair

