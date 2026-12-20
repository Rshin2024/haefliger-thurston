import Family.AInterface
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Scalar and tensor signals with the ultralimit pairing. -/
noncomputable section
namespace HTFamily.A
open Filter MeasureTheory

variable {d : ℕ}

abbrev uf := (hyperfilter ℕ).toFilter

def sdot (u v : Weight d) : ℝ := limUnder uf (fun n => ∫ x, u n x * v n x)

def tdot (U V : Probe d) : ℝ := limUnder uf (test U V 1)

def comp (U : Probe d) (j : Ind d) : Weight d := fun n x => U n x j

def weigh (w : Weight d) (U : Probe d) : Probe d := fun n x => w n x • U n x

structure Key (d : ℕ) where
  a : Maps d
  w : Weight d
  actor : uniformD a
  weight : lip w

def read (T : Fin 2 → Maps d → Probe d) (i : Fin 2) (k : Key d) : Probe d :=
  weigh k.w (T i k.a)

def scan (Z : Weight d) (k : Key d) : Weight d := k.w * half k.a Z

structure Realization (d : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  z : Probe d → H
  add : ∀ {U V : Probe d}, good U → good V → z (U+V) = z U + z V
  smul : ∀ {U : Probe d}, good U → ∀ c : ℝ, z (c • U) = c • z U
  inner : ∀ {U V : Probe d}, good U → good V → inner ℝ (z U) (z V) = tdot U V

end HTFamily.A
