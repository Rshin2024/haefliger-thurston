import PrefixConjugationResult
/-!
# A single smallness threshold for all spatial orders of both flows

The bound C_r B L^r on the displacement uses the same L and B as the
generator. The time interval includes both +1 and -1.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Torus
open MeasureTheory Smooth Phase Finset Set
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {B L z : ℝ}
    {F : Field ι}

def highCost (ι : Type) [Fintype ι] (r : ℕ) :=
  Evaluation.normCost ι r * Evaluation.Map.cost ι (Evaluation.height ι 1 r) r

namespace Regular

def coords (h : Regular F) : Evaluation.Field ι :=
  (Evaluation.Map.mk F h.smooth).coord

lemma coords_vector (h : Regular F) (x : Space ι) : Evaluation.vector h.coords x = F x :=
  Evaluation.basis_repr _

def signedFlow (h : Regular F) (z : ℝ) : Evaluation.Flow z h.coords where
  map s := wind F (s*z)
  regular := h.joint.comp ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd)
  start x := by rw [zero_mul,h.initial]
  velocity s x := by
    have e := (h.velocity (s*z) x).scomp (h:=fun a => a*z) s ((hasDerivAt_id' s).mul_const z)
    rw [one_mul,smul_neg] at e
    rw [h.coords_vector,neg_smul]
    exact e

lemma coords_bound (h : Regular F)
    (hb : ∀ x r, ‖iteratedFDeriv ℝ r F x‖ ≤ B*L^r) (r : ℕ) (i : ι) :
    Evaluation.All L r 0 B (h.coords i) := by
  intro x l _
  have e := (EuclideanSpace.proj (𝕜:=ℝ) i).norm_iteratedFDeriv_comp_left h.smooth.contDiffAt
    (show (l.length : WithTop ℕ∞) ≤ ∞ by simp) (x:=x)
  apply (Evaluation.jet_le _ _ _).trans
  exact e.trans ((mul_le_of_le_one_left (norm_nonneg _) (Evaluation.proj_norm i)).trans
    (hb x l.length))

lemma one_shift (h : Regular F) (hL : 1 ≤ L) (hB : 0 ≤ B) (he : (1+Fintype.card ι)*(B*L) ≤ 1/2)
    (hb : ∀ x r, ‖iteratedFDeriv ℝ r F x‖ ≤ B*L^r) (r : ℕ) (i : ι) :
    Evaluation.All L r (0+1) 1 (h.coords i) := by
  have e : B*L ≤ 1 := by
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)) (show 0 ≤ B*L by positivity)]
  intro x l hl
  apply (h.coords_bound hb r i x l hl).trans
  rw [Nat.sub_zero,one_mul]
  have a := mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ L^(l.length-(0+1)))
  rw [one_mul,mul_assoc,←pow_succ'] at a
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega : l.length ≤
    l.length-(0+1)+1)) hB).trans a

lemma small (h : Regular F) (hz : |z| ≤ 1) (hL : 1 ≤ L) (hB : 0 ≤ B)
    (he : (1+Fintype.card ι)*(B*L) ≤ 1/2) (hb : ∀ x r, ‖iteratedFDeriv ℝ r F x‖ ≤ B*L^r) :
    Evaluation.Small z h.coords := by
  refine ⟨hz,B*L,?_,?_⟩
  · apply le_trans _ he
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (mul_le_of_le_one_left (Nat.cast_nonneg _) hz).trans (le_add_of_nonneg_left zero_le_one)
  · intro i j x
    have e := h.coords_bound hb 1 j x [i] le_rfl
    rwa [Evaluation.jet_cons,Evaluation.jet_nil,List.length_singleton,Nat.sub_zero,pow_one] at e

theorem high (h : Regular F) (hz : |z| ≤ 1) (hL : 1 ≤ L) (hB : 0 ≤ B)
    (he : (1+Fintype.card ι)*(B*L) ≤ 1/2) (hb : ∀ x r, ‖iteratedFDeriv ℝ r F x‖ ≤ B*L^r)
    (r : ℕ) :
    Evaluation.Frechet r (highCost ι r*B*L^r) (fun x => wind F z x-x) := by
  let Φ := h.signedFlow z
  let C := Evaluation.Map.cost ι (Evaluation.height ι 1 r) r
  have hc : 0 ≤ C := zero_le_one.trans (Evaluation.Map.cost_one ι (Evaluation.height_nn ι zero_le_one r) r)
  have hh := h.one_shift hL hB he hb r
  have h₀ := h.small hz hL hB he hb
  have hd : Evaluation.Difference (wind F z) id r (B*C*L^r) := by
    intro i
    refine ⟨Φ.shift 1 i,?_,?_⟩
    · intro x
      change wind F (1*z) x i - x i = wind F z x i - x i
      rw [one_mul]
    · intro x l hl
      have hv (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
          |-z * Evaluation.jet ((Φ.stage s).pull (h.coords i)) x l| ≤ B*C*L^r := by
        rw [abs_mul,abs_neg]
        apply (mul_le_of_le_one_left (abs_nonneg _) hz).trans
        have e := Φ.pull_tame (q:=0) h₀ hL zero_le_one hh (h.coords_bound hb r i) (by omega)
          hs x l hl
        exact e.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hl) (mul_nonneg hB hc))
      have e := Evaluation.unit_mvt (fun s _ => Φ.coord_velocity l x i s) hv
        (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
      rw [Φ.coord_start] at e
      rw [Evaluation.Flow.shift,Evaluation.jet_sub,one_pow,mul_one]
      exact e
  have e := hd.frechet (by positivity) ((h.atTime z).sub contDiff_id)
  rw [show Evaluation.normCost ι r*(B*C*L^r) = highCost ι r*B*L^r from by
    unfold highCost C;ring] at e
  exact e

end Regular
end HaefligerThurston.Prefix.Torus
