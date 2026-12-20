import FiniteDirect.RelationsData

/-! Polynomial coordinates recording face labels and their barycentric data. -/
noncomputable section
namespace FiniteDirect.Recovery.Relations.Poly
open FiniteOrderTools Hur FiniteGerms FiniteTransport
open scoped Topology ContDiff

abbrev Inc (p q : ℕ) := Fin (p+1) ↪o Fin (q+1)

instance incFintype (p q : ℕ) : Fintype (Inc p q) :=
  Fintype.ofInjective (fun v => (v : Fin (p+1) → Fin (q+1)))
    DFunLike.coe_injective

abbrev Tests (A : Type) (q : ℕ) :=
  Σ p : Fin (q+1), A × Inc p.val q × Option (Fin (p.val+1))

variable {A Y : Type} [TopologicalSpace Y] {p q j : ℕ}

def restrict (f : C(Δ q,Y)) (v : Inc p q) : C(Δ p,Y) :=
  f.comp (Above.indexMap v)

def monomial (v : Inc p j) (a : Option (Fin (p+1))) (x : Parameters j) : ℝ :=
  (∏ i, x (v i)) * a.elim 1 (fun i => x (v i))

open Classical in
def eval (f : C(Δ j,Y)) (x : Parameters j) (d : C(Δ p,Y))
    (a : Option (Fin (p+1))) : ℝ :=
  ∑ v : Inc p j, if restrict f v = d then monomial v a x else 0

def marks (g : A → C(Δ q,Y)) (f : C(Δ j,Y)) (x : Parameters j) :
    Tests A q → ℝ :=
  fun t => eval f x (restrict (g t.2.1) t.2.2.1) t.2.2.2

end FiniteDirect.Recovery.Relations.Poly
