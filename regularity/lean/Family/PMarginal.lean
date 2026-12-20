import Family.WBase
import Disproof.PMarginal

/-! One- and two-cell marginals for the finite uniform law. -/
noncomputable section
namespace HTFamily

variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [Nonempty Ω]

theorem wave_avg_one (i : I) (f : Ω → ℝ) :
    avg (fun x : I → Ω => f (x i)) = avg f :=
  HTNegative.wave_avg_one i f

theorem wave_avg_two {i j : I} (hij : i ≠ j) (f : Ω → Ω → ℝ) :
    avg (fun x : I → Ω => f (x i) (x j)) = avg (fun a => avg (f a)) :=
  HTNegative.wave_avg_two hij f

theorem wave_avg_mul {i j : I} (hij : i ≠ j) (f g : Ω → ℝ) :
    avg (fun x : I → Ω => f (x i) * g (x j)) = avg f * avg g :=
  HTNegative.wave_avg_mul hij f g

end HTFamily
