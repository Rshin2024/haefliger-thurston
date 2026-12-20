import Peak.LInterface

/-!
# Finite mask data

A binary test on each ordered pair records the relative distance.
A second index gives the dyadic Jacobian interval for each actor.
-/
noncomputable section
namespace Peak.Layer
variable {d : Shape} {ι : Type} {q n : ℕ}

def clip (x : ℝ) := max 0 (min 1 x)
def gate (b : Bool) (x : ℝ) := if b then clip (2 - x) else clip (x/4 - 1)
def level (j : ℕ) : ℝ := (1/2 : ℝ)^j
def rise (j : ℕ) (x : ℝ) := clip (x / level j - 1)
def hat (j : ℕ) (x : ℝ) := rise j x - if j = 0 then 0 else rise (j-1) x
def base (b : ℝ) := clip (2*b - 1)

abbrev Key (ι : Type) (q : ℕ) := ((ι × ι) → Bool) × (ι → Fin (q+1))
def input (n k : ℕ) (f : ι → D d) (y : E d) (p : ι × ι) :=
  min 8 (band n k / ((n:ℝ)+1) * dist (f p.1 y) (f p.2 y))
def value [Fintype ι] (l : Key ι q) (a : ι → ℝ) (u : ι × ι → ℝ) (b : ℝ) : ℝ :=
  base b * (∏ p, gate (l.1 p) (u p)) * ∏ i, hat (l.2 i).val (a i)
def mask [Fintype ι] (G : Grid d n) (f : ι → D d) (l : Key ι q) : Weight d :=
  fun k y => value l (fun i => jac (f i) y) (input n k f y) (G.total y)

end Peak.Layer
