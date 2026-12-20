import Peak.WBase

/-! # Probe products and the two one-mask majorants -/
noncomputable section
namespace Peak.Grid
open Equiv Metric MeasureTheory Filter

variable {d : Shape} {n : ℕ}

def pulse (G : Grid d n) (q : Cell d n) (t : Tone d) (i : Fin d.p)
    (g : D d) (W : Weight d) (x : E d) : Tensor d :=
  fun l => (G.amp * G.bump q (g x) * W t.band (g x) * t.eval i (g x)) *
    ampT (fderiv ℝ (g : E d → E d) x) t.θ l

def meanGram (G : Grid d n) {Ω : Type} [Fintype Ω] (u : Fin n → Ω → Tone d)
    (i j : Fin d.p) (g h : D d) (W V : Weight d) (x : E d) : ℝ :=
  ∑ q, avg (fun k : Fin n => avg (fun b =>
    dot (G.pulse q (u k b) i g W x) (G.pulse q (u k b) j h V x)))

def firstCell (G : Grid d n) (q : Cell d n) (t : Tone d)
    (g : D d) (W : Weight d) (x : E d) : ℝ :=
  G.amp * G.bump q (g x) * W t.band (g x) * jac g x *
    ‖dual (trans (fderiv ℝ (g : E d → E d) x) t.θ)‖ ^ d.d

def secondCell (G : Grid d n) (q : Cell d n) (t : Tone d) (i : Fin d.p)
    (g : D d) (W : Weight d) (x : E d) : ℝ :=
  (G.amp * G.bump q (g x))^2 * W t.band (g x) * (t.eval i (g x))^2 * (jac g x)^2 *
    ‖dual (trans (fderiv ℝ (g : E d → E d) x) t.θ)‖ ^ (2*d.d)

def gram (G : Grid d n) (z : Cell d n → Tone d) (i j : Fin d.p)
    (g h : D d) (W V : Weight d) : ℝ :=
  ∫ x, dot (G.probe z i g W x) (G.probe z j h V x)

def first (G : Grid d n) (z : Cell d n → Tone d) (g : D d) (W : Weight d) : ℝ :=
  ∫ x, ∑ q, G.firstCell q (z q) g W x

def second (G : Grid d n) (z : Cell d n → Tone d) (i : Fin d.p)
    (g : D d) (W : Weight d) : ℝ :=
  ∫ x, ∑ q, G.secondCell q (z q) i g W x

def meanFirst (G : Grid d n) {Ω : Type} [Fintype Ω] (u : Fin n → Ω → Tone d)
    (g : D d) (W : Weight d) (x : E d) : ℝ :=
  ∑ q, avg (fun k : Fin n => avg (fun b => G.firstCell q (u k b) g W x))

def meanSecond (G : Grid d n) {Ω : Type} [Fintype Ω] (u : Fin n → Ω → Tone d)
    (i : Fin d.p) (g : D d) (W : Weight d) (x : E d) : ℝ :=
  ∑ q, avg (fun k : Fin n => avg (fun b => G.secondCell q (u k b) i g W x))

end Peak.Grid
