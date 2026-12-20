import Peak.WBase
import Peak.RMatrixDefs

noncomputable section
namespace Peak

variable {d : Shape}

/-- One directional curl against a cell carrying its own mask. -/
def rTerm (f : Scalar d) (b : D d) (t : Tone d) (i : Fin d.p)
    (w c W : Scalar d) (j k : I d) (y : E d) : ℝ :=
  w y * W (b y) * c y * t.eval i (b y) *
    (fderiv ℝ f y (basis j) * rQ b t.θ y k -
      fderiv ℝ f y (basis k) * rQ b t.θ y j)

end Peak
