import Peak.WObs
import Peak.WSInterface
import Peak.WGridInterface

/-! # Separation at the wavelength of the selected band -/

namespace Peak
open Filter

variable {d : Shape}

def Separated (N : ℕ → ℕ) (g h : Maps d) (W V : ℕ → Weight d) : Prop :=
  ∀ᶠ m in atTop, ∀ x (k : Fin (N m)),
    band (N m) k.val * dist (g m x) (h m x) < 1 →
      W m k.val (g m x) = 0 ∨ V m k.val (h m x) = 0

theorem Separated.symm {N : ℕ → ℕ} {g h : Maps d} {W V : ℕ → Weight d}
    (hs : Separated N g h W V) : Separated N h g V W :=
  hs.mono fun m hm x k hx => (hm x k (by rwa [dist_comm] at hx)).symm

end Peak
