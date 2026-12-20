import Bare.Faces

/-! # Existence and uniqueness of the continuous derivative map -/
noncomputable section
namespace StandardGerms
open RegularityProfile.Audit
open scoped Topology unitInterval

theorem determined {r : ℕ∞} {n : ℕ} {D F : C(BGerms r n,BGL n)}
    (d : Derivative D) (f : Derivative F) : D = F := by
  apply ContinuousMap.ext
  intro x
  induction x using Quot.ind with
  | mk z =>
    obtain ⟨k,t,u⟩ := z
    obtain ⟨v,e,q⟩ := d k t u
    obtain ⟨w,h,p⟩ := f k t u
    have eq : v = w := funext fun i => Units.ext ((e i).trans (h i).symm)
    subst w
    exact q.trans p.symm

theorem sendsVertex (n : ℕ) : linearChange n (vertex n) = stringVertex n :=
  quotientChange_cell _ _

section
variable [s : RegularityProfile.Regularity]

theorem onStrings (n k : ℕ) (t : Simplex k) (u : Chain s.val n k) :
    germChange n (Quot.mk _ ⟨k,t,u⟩) = fatCell (stringFace n) k (t,u) :=
  quotientChange_cell _ _

def normal (n : ℕ) : C(BGerms s.val n,BGL n) where
  toFun z := (linearChange n).symm (stringNormal n (germChange n z))
  continuous_toFun := (linearChange n).symm.continuous.comp
    ((stringNormal n).continuous.comp (germChange n).continuous)

theorem normal_commutes (n : ℕ) (z : BGerms s.val n) :
    linearChange n (normal n z) = stringNormal n (germChange n z) :=
  (linearChange n).apply_symm_apply _

theorem induced (n : ℕ) : Derivative (normal n) := by
  intro k t u
  refine ⟨stringDerivative n k u,fun i => rfl,?_⟩
  apply (linearChange n).injective
  rw [normal_commutes, onStrings]
  exact (quotientChange_cell _ _).symm

def toStrings (n : ℕ) : Fiber (normal n) ≃ₜ StringFiber n := by
  refine ((germChange n).prodCongr
    ((Homeomorph.refl I).arrowCongr (linearChange n))).subtype ?_
  intro z
  change z.2 0 = normal n z.1 ∧ z.2 1 = vertex n ↔
    linearChange n (z.2 0) = stringNormal n (germChange n z.1) ∧
      linearChange n (z.2 1) = stringVertex n
  rw [← normal_commutes, ← sendsVertex, (linearChange n).injective.eq_iff,
    (linearChange n).injective.eq_iff]
end

theorem unique (n : ℕ) (r : ℕ∞) (hr : 1 ≤ r) :
    ∃! D : C(BGerms r n,BGL n), Derivative D :=
  ⟨@normal ⟨r,hr⟩ n,@induced ⟨r,hr⟩ n,fun _ h => determined h (@induced ⟨r,hr⟩ n)⟩

def comparison (n : ℕ) (r : ℕ∞) (hr : 1 ≤ r)
    (D : C(BGerms r n,BGL n)) (h : Derivative D) :
    Fiber D ≃ₜ RegularityProfile.Fiber r hr n := by
  have e := determined h (@induced ⟨r,hr⟩ n)
  subst D
  exact (@toStrings ⟨r,hr⟩ n).trans (@stringFiberHomeo ⟨r,hr⟩ n).symm

#print axioms unique
#print axioms comparison

end StandardGerms
