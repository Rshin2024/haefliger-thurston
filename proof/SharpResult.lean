import SharpFields

/-!
# The exact second-homology criterion for Laurent currents on nested supports

All that remains of the support assumptions is a chain of regions with
cutoffs, plus one coefficient whose square is nonzero. The untruncated
Lie algebras, bracket, grading and rational differential are constructed.
-/

namespace HaefligerThurston.Sharp.Laurent
noncomputable section
open HaefligerThurston.WeightedCE HaefligerThurston.WeightedCE.Grading
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℚ A]
  {C : Chart ι A} {T₀ T V U S B : Submodule ℚ (ι → A)}

variable (inner : Collar C T₀ T) (tc : Collar C T V) (vc : Collar C V U)
    (uc : Collar C U S) (sc : Collar C S B)

def sample (i : ℕ) : (ι → A) →ₗ[ℚ] Laurent sc.outer :=
  (comparison tc vc uc sc).f ∘ₗ (current inner).T i

lemma detects (i : ℕ) (X : ι → A) (hx : X ∈ T₀) (he : sample inner tc vc uc sc i X = 0) :
    X = 0 := by
  let e : T ≤ B := tc.sub.trans (vc.sub.trans (uc.sub.trans sc.sub))
  change includeSeries sc.outer inner.outer e (pure inner.outer i (toOuter inner X)) = 0 at he
  rw [inc_pure,pure_eq_zero] at he
  have eq : toOuter inner X = 0 :=
    Submodule.inclusion_injective e (he.trans (map_zero _).symm)
  exact (inner.id _ hx).symm.trans (congrArg Subtype.val eq)

lemma preserves_ind (i : ℕ) {X Y : ι → A} (hx : X ∈ T₀) (hy : Y ∈ T₀)
    (hi : LinearIndependent ℚ ![X,Y]) :
    LinearIndependent ℚ ![sample inner tc vc uc sc i X,sample inner tc vc uc sc i Y] := by
  rw [LinearIndependent.pair_iff] at hi ⊢
  intro s t h
  apply hi
  apply detects inner tc vc uc sc i _ (T₀.add_mem (T₀.smul_mem s hx) (T₀.smul_mem t hy))
  rw [map_add,map_smul,map_smul,h]

include inner in
/-- a and q are the lower source and target weights, N and R the upper
cutoffs. The statement is a property of actual rational chains, using
the images of the slotwise projections as models of the truncated chains. -/
theorem sharp_window [Nontrivial ι]
    {i : ι} {f : A} (h : axis i f ∈ T₀) (hf : f*f ≠ 0)
    {a q N R : ℕ} (hq : q ≤ a) (hr : R ≤ N) :
    KillsTwo (comparison tc vc uc sc) a q N R ↔
      R ≤ a ∨ (2*q ≤ a ∧ R+q ≤ max N (2*a)) := by
  obtain ⟨j,hj⟩ := exists_ne i
  refine criterion (realizes tc vc uc sc a) (current inner) ?_ ?_ hq hr
  · refine ⟨C.coord j • axis i f, axis i f,h,?_,?_⟩
    · rw [anti,test_br,ite_eq_right (Ne.symm hj),neg_zero]
    · exact preserves_ind inner tc vc uc sc a (inner.inner.coord _ h j) h (independent C hf i j)
  · let Y := C.coord i • axis i f
    have hy : Y ∈ T₀ := inner.inner.coord _ h i
    refine ⟨axis i f,Y,hy,?_⟩
    intro eq
    have hz := detects inner tc vc uc sc (max N (2*a)) _
      (inner.inner.mixed (axis i f) _ hy) eq
    unfold Y at hz
    rw [test_br,ite_eq_left rfl] at hz
    exact hf (by simpa [axis] using congrFun hz i)

end
end HaefligerThurston.Sharp.Laurent
