import Bare.Derivative
import Result.Exact

/-! # The result using only consecutive arrows and actual orders

All spaces, maps and the proposition 'Conjecture' in the theorem
statements are defined in Bare.Question, which imports only Mathlib.
In particular the plane statements use literal order 2 and dimension 2.
-/
noncomputable section
namespace StandardGerms
open Cardinal
open scoped Topology TensorProduct

theorem inhabited (n : ℕ) (r : ℕ∞) (hr : 1 ≤ r)
    (D : C(BGerms r n,BGL n)) (h : Derivative D) :
    Nonempty (Fiber D) :=
  ⟨(comparison n r hr D h).symm (@RegularityProfile.basepoint ⟨r,hr⟩ n)⟩

theorem criterion (n : ℕ) (r : ℕ∞) (hr : 1 ≤ r)
    (D : C(BGerms r n,BGL n)) (h : Derivative D) :
    (∀ x : Fiber D, ∀ i : ℕ, i ≤ 2*n → Subsingleton (π_ i (Fiber D) x)) ↔
      n ≤ 1 ∨ r = 1 ∨ r = ⊤ := by
  let e := comparison n r hr D h
  refine Iff.trans ?_ (RegularityProfile.with_zero n r hr)
  exact ⟨RegularityProfile.carry_through e.symm, RegularityProfile.carry_through e⟩

theorem plane (D : C(BGerms 2 2,BGL 2)) (h : Derivative D) (x : Fiber D) :
    (∀ i : ℕ, i ≤ 3 → Subsingleton (π_ i (Fiber D) x)) ∧
    Nontrivial (π_ 4 (Fiber D) x) ∧ #(π_ 4 (Fiber D) x) = 2 ^ ℵ₀ ∧
    Module.rank ℚ (ℚ ⊗[ℤ] Additive (π_ 4 (Fiber D) x)) = 2 ^ ℵ₀ := by
  let e := comparison 2 2 (by decide) D h
  let q := PlainHaefliger.onHomotopy e x
  obtain ⟨lo,nonzero,many,rk⟩ := RegularityProfile.plane 1 (by decide) (e x)
  refine ⟨fun i hi => (q i).subsingleton_congr.mpr (lo i (by omega)), ?_,
    (Cardinal.mk_congr (q 4)).trans many,?_⟩
  · rw [← not_subsingleton_iff_nontrivial, (q 4).subsingleton_congr]
    exact not_subsingleton_iff_nontrivial.mpr nonzero
  · exact (RegularityProfile.rationalize 2 x).trans
      ((RegularityProfile.transfer_rank 2 e x).trans
        ((RegularityProfile.rationalize 2 (e x)).symm.trans rk))

theorem counterexample :
    ∃ D : C(BGerms 2 2,BGL 2), Derivative D ∧
      ∃ f : C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1), Fiber D),
        ¬ ∃ g : C(↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 5)) 1), Fiber D),
          ∀ z : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1),
            g ⟨z.val,Metric.sphere_subset_closedBall z.property⟩ = f z := by
  obtain ⟨D,h,_⟩ := unique 2 2 (by decide)
  let e := comparison 2 2 (by decide) D h
  obtain ⟨family,ne,nonext⟩ := RegularityProfile.sharp_family 1 2
    (by decide) (by decide) 4 (by decide)
  obtain ⟨f,_,hf⟩ := RegularityProfile.transfer_family (k:=4) e family ne nonext
  exact ⟨D,h,f (fun _ => false),hf _⟩

theorem refutation : ¬ Conjecture := by
  intro proposed
  obtain ⟨D,h,_⟩ := unique 2 2 (by decide)
  obtain ⟨x⟩ := inhabited 2 2 (by decide) D h
  exact (not_subsingleton_iff_nontrivial.mpr (plane D h x).2.1)
    (proposed 2 (by decide) 2 (by decide) D h x 4 le_rfl)

#print axioms inhabited
#print axioms criterion
#print axioms plane
#print axioms counterexample
#print axioms refutation

end StandardGerms
