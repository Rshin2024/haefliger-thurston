import Ortho.Homology
import Ortho.Exact
import Ortho.Spheres
import Ortho.Coordinates

/-!
# The real orthogonal normal classifier at every allowed order

Use BOFiber for the orthogonal matrix bar. The last comparison presents
both classifier spaces using consecutive arrows only.
-/

noncomputable section
namespace RegularityProfile.Ortho
open scoped Topology

abbrev StringBOFiber (r : ℕ∞) (hr : 1 ≤ r) (n : ℕ) := @StringFiber ⟨r,hr⟩ n

def stringEquiv (n : ℕ) (r : ℕ∞) (hr : 1 ≤ r) :
    ContinuousMap.HomotopyEquiv (Fiber r hr n) (StringBOFiber r hr n) :=
  (atOrder n r hr).trans (@stringFiberHomeo ⟨r,hr⟩ n).toHomotopyEquiv

theorem string_pointwise (n : ℕ) (hn : 0 < n) (r : ℕ∞) (hr : 1 ≤ r)
    (x : StringBOFiber r hr n) :
    (∀ i : ℕ, i ≤ 2*n → Subsingleton (π_ i (StringBOFiber r hr n) x)) ↔
      n = 1 ∨ r = 1 ∨ r = ⊤ := by
  let e := (stringEquiv n r hr).symm
  refine Iff.trans ?_ (RegularityProfile.pointwise n hn r hr (e x))
  exact forall_congr' fun i => imp_congr_right fun _ => (piEquiv e x i).subsingleton_congr

theorem string_spheres (n : ℕ) (hn : 0 < n) (r : ℕ∞) (hr : 1 ≤ r) :
    (∀ i : ℕ, i ≤ 2*n → ∀ f : C(Sphere i,StringBOFiber r hr n), Bounds f) ↔
      n = 1 ∨ r = 1 ∨ r = ⊤ :=
  (fill_iff (stringEquiv n r hr) (2*n)).trans (RegularityProfile.sphere_pair n hn r hr)

theorem string_exact_through (n r N : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r)
    (h : 1 ≤ (r : ℕ∞)) (x : StringBOFiber r h n) :
    (∀ i : ℕ, i ≤ N → Subsingleton (π_ i (StringBOFiber r h n) x)) ↔
      N < n + max 2 ((n-1)/(r-1)+1) := by
  let e := (stringEquiv n r h).symm
  refine Iff.trans ?_ (RegularityProfile.exact_through n r N hn hr h (e x))
  exact forall_congr' fun i => imp_congr_right fun _ => (piEquiv e x i).subsingleton_congr

#print axioms matrix_topology
#print axioms stringsHomeo
#print axioms edgeFace_formula
#print axioms asLinear_coordinates
#print axioms inclusion_cell
#print axioms embedding
#print axioms retraction
#print axioms retractHomotopy
#print axioms classifier_recovers
#print axioms barEquiv
#print axioms fiberEquiv
#print axioms atOrder
#print axioms atOrder_basepoint
#print axioms atOrder_invPoint
#print axioms lower_square
#print axioms lower_path
#print axioms lower_comp
#print axioms piEquiv
#print axioms piMulEquiv
#print axioms piAddEquiv
#print axioms bounds_iff
#print axioms singularIso
#print axioms pointwise
#print axioms every_pair
#print axioms sphere_pair
#print axioms classification
#print axioms sphere_classification
#print axioms zero_contractible
#print axioms with_zero
#print axioms sphere_with_zero
#print axioms at_one
#print axioms one_fill
#print axioms through_succ
#print axioms exact_first
#print axioms exact_rank
#print axioms exact_homology
#print axioms first_possible
#print axioms exact_through
#print axioms exact_extensions_at
#print axioms exact_spheres
#print axioms change_of_order
#print axioms stringFiberHomeo
#print axioms stringEquiv
#print axioms string_pointwise
#print axioms string_spheres
#print axioms string_exact_through

end RegularityProfile.Ortho
