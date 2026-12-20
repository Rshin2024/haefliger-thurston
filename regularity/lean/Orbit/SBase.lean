import Orbit.WSInterface

/-! # A rectangular frequency grid concentrated near each color's axis -/
noncomputable section
namespace HTOrbit.S
open Filter

variable {d : Shape} {m n : ℕ}

abbrev Sample (d : Shape) (m : ℕ) := I d → Fin m

def vec (δ : ℝ) (i : I d) (v : Sample d m) : E d :=
  (3/2:ℝ) • basis i + δ • ∑ j : I d, ((v j).val / (m : ℝ)) • basis j

def dir (w : E d) : E d := ‖w‖⁻¹ • w

def gridMean (m : ℕ) (δ L : ℝ) (i : I d) (z : E d) : ℝ :=
  avg (fun v : Sample d m => Real.cos (L * inner ℝ (vec δ i v) z))

def Far (C η : ℝ) (n : ℕ) {α : Type} [Fintype α] (w : I d → α → E d) : Prop :=
  ∀ i : I d, ∀ z : E d, ‖z‖ ≤ C →
    avg (fun k : Fin n => if 1 ≤ band n k.val * ‖z‖ then
      |avg (fun v => Real.cos (band n k.val * inner ℝ (w i v) z))| else 0) ≤ η

end HTOrbit.S
