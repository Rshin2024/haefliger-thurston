import Gap.SErrorCore
import Gap.SHaar
import Gap.SFubini
import Gap.SLinear

/-! # Integrated amplitude and argument errors on a root interval -/

noncomputable section
namespace Gap.S

theorem traceAt_diff {N X R r x : ℝ} {A : Mat ℝ} (h : Params N X R)
    (hd : A.det = 1) (hb : A.Bound X) (hr : Root A N R r) (hx : |x-r| ≤ R) :
    |traceAt N A x - linAt N A r x| ≤ 160*X^3*R + 8704*X^5*N*R^2 :=
  traceAt_diff_aux h hd hb hr hx (ker_int h.n h.x hd hb x) (lin_int h hr x)
    (haar_shift_int (zero_lt_one.trans_le h.n) (A.mob x) (tangent A r x))

end Gap.S
