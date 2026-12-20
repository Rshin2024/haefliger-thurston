import Cocycle

/-! The first-slot calculation in the Weyl algebra proof. Here multiplication by
sᵢ on a differential operator is *right* multiplication by the coordinate xᵢ. -/

namespace HaefligerThurston
variable {ι A : Type} [Fintype ι] [CommRing A] [Algebra ℚ A] [DecidableEq ι]
  (C : Chart ι A)

def simpleOp (v : ι → A) (i : ι) (u : A) := u * v i

/-- Right multiplication in the operator algebra is precomposition. -/
def atCoord (i : ι) (u : A) := C.coord i * u

theorem right_action (P : ι → A) (D : ι → A → A) (g : A → A) (u : A) (k : ι) :
    rho C P (fun i => (D i) ∘ g) k u = rho C P D k (g u) := rfl

theorem anchored_formula (P v : ι → A) (f u : A) (k : ι) :
    rho C (f • P) (simpleOp v) k u - rho C P (simpleOp v) k (f*u) =
    -(act C P f * (u * v k)) - act C v f * (u * P k) := by
  have eq (Z : ι → A) (w : A) :
       rho C Z (simpleOp v) k w =
         act C Z w * v k + w * act C Z (v k) - w * act C v (Z k) := by
    have aux : (∑ j, C.d j (Z k) * (w * v j)) = w * act C v (Z k) := by
      unfold act; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [rho]; unfold simpleOp
    rw [aux, act_mul]; ring
  rw [eq, eq, act_mulfield, act_mulfield, Pi.smul_apply, smul_eq_mul,
      act_mul, act_mul]
  ring

theorem coordinate_dual_and_trace (i j k l : ι) (u : A) :
    rho C (shear C j i) (simpleOp (tr k)) l u -
    rho C (tr j) (simpleOp (tr k)) l (atCoord C i u) =
    -(if i=j then u*(tr k l) else 0) - (if i=k then u*(tr j l) else 0) := by
  have id0 : shear C j i = C.coord i • (tr j) := by
    funext r; simp [shear, tr, axis, mul_ite]
  rw [id0,atCoord,anchored_formula,act_coord,act_coord]
  simp [tr, axis, ite_mul]
  split_ifs <;> simp_all

/-- The translated action of every quadratic coefficient on the anchor vanishes. -/
theorem quadratic_anchor (P v : ι → A) (f g u : A) (k : ι) :
    (rho C ((f*g) • P) (simpleOp v) k u -
      rho C (g • P) (simpleOp v) k (f*u)) -
    (rho C (f • P) (simpleOp v) k (g*u) -
      rho C P (simpleOp v) k (f*(g*u))) = 0 := by
  rw [mul_smul, anchored_formula, anchored_formula, act_mulfield, Pi.smul_apply, smul_eq_mul]
  ring

end HaefligerThurston
