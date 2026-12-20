import Peak.WIntegrals
import Peak.RChange

/-! # Integrate a pointwise bound by the transported mask mass -/

noncomputable section
namespace Peak.GridData
open MeasureTheory

variable {d : Shape} {n : ℕ} {x : E d} {r β a L Cg : ℝ}
  {G : Grid d n} {g : D d} {W : Weight d}

theorem mass_compare (hG : GridData x r β a L G) (cg : ctrl Cg g)
    (hW : ∀ k, k < n → Continuous (W k)) {H : Scalar d} {K : ℝ}
    (hH : Integrable H)
    (hb : ∀ y, H y ≤ K * (jac g y * avg (fun k : Fin n =>
      G.amp^2 * (G.total (g y))^2 * W k.val (g y) / (2*(d.p:ℝ))))) :
    (∫ y, H y) ≤ K * G.mass W := by
  let f (k : Fin n) (y : E d) := G.amp^2 * (G.total y)^2 * W k.val y / (2*(d.p:ℝ))
  let F (y : E d) := avg (fun k => f k y)
  have hi : ∀ k, Integrable (f k) := hG.mass_integrable hW
  have hF : Integrable F := Peak.W.integrable_avg f hi
  have hm : (∫ y, F y) = G.mass W := Peak.W.integral_avg f hi
  calc
    _ ≤ ∫ y, K * (jac g y * F (g y)) :=
      integral_mono hH (((cg.integrable_change F).mp hF).const_mul K) hb
    _ = K * G.mass W := by rw [integral_const_mul, cg.integral_change F, hm]

end Peak.GridData
