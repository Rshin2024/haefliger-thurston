import SmoothWindow

/-!
# Second homology as a quotient of cycles by boundaries

The last theorem states the exact criterion as an equality of linear maps.
The list of input assumptions is only the ball and cutoff inequalities
and a finite set of coordinates of cardinality at least two.
-/
noncomputable section
namespace HaefligerThurston.Sharp
open HaefligerThurston.WeightedCE HaefligerThurston.WeightedCE.Grading
variable {L W : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing W] [LieAlgebra ℚ W]
    {D : Grading W} {G : Grading L} {a b N U : ℕ}

def cycles (G : Grading L) (a N : ℕ) : Submodule ℚ (E L) :=
  G.band a N 2 ⊓ LinearMap.ker (G.bd N)

def bounds (G : Grading L) (a N : ℕ) : Submodule ℚ (cycles G a N) :=
  (G.boundaries a N).comap (cycles G a N).subtype

lemma boundary_cycle {z : E L} (h : z ∈ G.boundaries a N) : z ∈ cycles G a N := by
  obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp h
  have e := bd_mem (k:=3) (show 0 ≤ (a:ℤ) by omega) hw
  have d := bd_sq (k:=3) (show 0 ≤ (a:ℤ) by omega) hw
  exact ⟨e,d⟩

abbrev second (G : Grading L) (a N : ℕ) := cycles G a N ⧸ bounds G a N

def cycleMap (F : GradedMap G D) (hab : b ≤ a) (hU : U ≤ N) :
    cycles G a N →ₗ[ℚ] cycles D b U :=
  let f := D.cut U ∘ₗ F.chain ∘ₗ (cycles G a N).subtype
  LinearMap.codRestrict _ f (by
    intro z
    have hz : z.val ∈ G.band a N 2 ∧ G.bd N z.val = 0 := z.property
    obtain ⟨h1,h2⟩ := F.induces (b:=b) (U:=U) (by omega) (by omega) (by omega) hz.1
    rw [hz.2,map_zero,map_zero] at h2
    exact ⟨h1,h2⟩)

def transition (F : GradedMap G D) (hab : b ≤ a) (hU : U ≤ N) :
    second G a N →ₗ[ℚ] second D b U :=
  (bounds G a N).mapQ (bounds D b U) (cycleMap F hab hU) (by
    intro z h
    change D.cut U (F.chain z.val) ∈ D.boundaries b U
    change z.val ∈ G.boundaries a N at h
    obtain ⟨v,hv,e⟩ := Submodule.mem_map.mp h
    obtain ⟨h1,h2⟩ := F.induces (b:=b) (U:=U) (by omega) (by omega) (by omega) hv
    rw [e] at h2
    exact Submodule.mem_map.mpr ⟨_,h1,h2⟩)

lemma transition_zero (F : GradedMap G D) (hab : b ≤ a) (hU : U ≤ N) :
    transition F hab hU = 0 ↔ KillsTwo F a b N U := by
  constructor
  · intro e z hz h0
    let x : cycles G a N := ⟨z,hz,h0⟩
    have ht := LinearMap.congr_fun e (Submodule.Quotient.mk x)
    rw [transition, Submodule.mapQ_apply,LinearMap.zero_apply,Submodule.Quotient.mk_eq_zero] at ht
    exact Submodule.mem_map.mp (show D.cut U (F.chain z) ∈ D.boundaries b U from ht)
  · intro h
    apply LinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on _ x ?_
    intro z
    rw [transition, Submodule.mapQ_apply, LinearMap.zero_apply,Submodule.Quotient.mk_eq_zero]
    exact (show D.cut U (F.chain z.val) ∈ D.boundaries b U from
      Submodule.mem_map.mpr (h z.val z.property.1 z.property.2))

end HaefligerThurston.Sharp

namespace HaefligerThurston.Smooth
open HaefligerThurston.Sharp

/-- The sharp criterion on rational degree-two homology. -/
theorem sharp_homology (ι : Type) [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {r R : ℝ} (hr : 0 < r) (h : r < R) {b d M N : ℕ}
    (hb : 1 ≤ b) (hd : b ≤ d) (hN : d < N) (hM : b < M) (hMN : M ≤ N) :
    transition (inclusion ι h) hd hMN = 0 ↔
      M ≤ d ∨ (2*b ≤ d ∧ M+b ≤ max N (2*d)) :=
  (transition_zero _ _ _).trans (exact_window ι hr h hb hd hN hM hMN)

end HaefligerThurston.Smooth
