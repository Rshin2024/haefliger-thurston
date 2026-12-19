import HigherRealTorusSpecialize
import FourierPassAPI

/-! Uniform estimates on actual tuples of normalized periodic vector
fields. These fields need not be small for the definitions to make sense. -/

noncomputable section
namespace HaefligerThurston.TorusCalc
open Smooth Evaluation Prefix.Phase AffinePlot.Sheets
open TorusJets (Labels)
open scoped ContDiff

variable {ι J : Type} [Fintype ι] [DecidableEq ι] {j r n h L : ℕ}
  {P : TorusJets.Precision} {B : P.Level} {M : ℝ}

structure Batch (ι : Type) [Fintype ι] (j : ℕ) where
  v : Fin j → Prefix.Torus.Field ι
  ok : ∀ i, Prefix.Torus.Regular (v i)

omit [DecidableEq ι] in
lemma size_smul {V : Prefix.Torus.Field ι} (hv : ContDiff ℝ ∞ V)
    (a : Rapid.Size V n M) (c : ℝ) : Rapid.Size (c • V) n (|c| * M) := by
  intro x k hk
  rw [iteratedFDeriv_const_smul_apply (hv.of_le (by simp)).contDiffAt,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (a x _ hk) (abs_nonneg _)

lemma coords_size {V : Prefix.Torus.Field ι} (g : Prefix.Torus.Regular V)
    (a : Rapid.Size V n M) (i : ι) : All 1 n 0 M (g.coords i) := by
  intro x l hl
  rw [one_pow,mul_one]
  have e := (EuclideanSpace.proj (𝕜:=ℝ) i).norm_iteratedFDeriv_comp_left
    g.smooth.contDiffAt (show (l.length : WithTop ℕ∞) ≤ ∞ by simp) (x:=x)
  exact (jet_le _ _ _).trans
    (e.trans ((mul_le_of_le_one_left (norm_nonneg _) (proj_norm i)).trans (a x _ hl)))

def standardTuple (ι : Type) [Fintype ι] [DecidableEq ι] (j : ℕ) :
    Tuple ι (Labels ι j) j where
  slot a i := input ι (a,i)
  per _ _ := IsPer.var _ _

namespace Batch
variable (U : Batch ι j) (t : Width.Param)

def Size (h : ℕ) (M : ℝ) := ∀ i, Rapid.Size (U.v i) h M
def actual (d : ℕ) (i : Fin j) : Space ι → Space ι := fun x => x + (t.val^d) • U.v i x

def sample : Data ι (Labels ι j) where
  t := t
  v a := (U.ok a.1).coords a.2
  per a v x := congrArg (fun w : Space ι => w a.2) ((U.ok a.1).per v x)

def run (x : B.G (standard ι) j) : Lifts ι := ((standardTuple ι j).move x).out (U.sample t)

lemma actual_eq (d : ℕ) : (standardTuple ι j).actual d (U.sample t) = U.actual t d := by
  funext i x
  rw [Tuple.actual,points,translate_value]
  exact congrArg (fun u : Space ι => x + (t.val^d) • u) ((U.ok i).coords_vector x)

variable {U}
omit [DecidableEq ι] in
lemma Size.mono (h : U.Size n M) {k : ℕ} {C : ℝ} (e : k ≤ n) (a : M ≤ C) :
    U.Size k C := fun i => (h i).mono e a

lemma Size.high (h : U.Size n M) : High (U.sample t) 1 n 0 M :=
  fun i => coords_size (U.ok i.1) (h i.1) i.2

lemma Size.low (h : U.Size n 1) : Low (U.sample t) n := h.high _

lemma specialize {p : Data ι J} (V : Tuple ι J j)
    (hp : p.t = t) (e : V.actual P.d p = U.actual t P.d) (x : B.G (standard ι) j) :
    (V.move x).out p = U.run t x :=
  V.det (standardTuple ι j) hp (e.trans (U.actual_eq t _).symm) _

theorem high (x : B.G (standard ι) j) :
    ∃ L : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (t : Width.Param), t.val ≤ δ → ∀ U : Batch ι j, U.Size L 1 →
        ∀ M, 1 ≤ M → U.Size (r+L) M → torusGauge (U.run t x) r ≤ t.val * (C*M) := by
  obtain ⟨L,δ,hd,e⟩ := motion_bound ((standardTuple ι j).move x)
  refine ⟨L,δ,hd,fun r => ?_⟩
  obtain ⟨C,hC,h⟩ := e r
  refine ⟨C,hC,fun t ht U hl M hM hu => torusGauge_le ?_⟩
  have he := h (U.sample t) M hM ht (hl.low t) (hu.high t)
  rw [pow_one] at he
  exact he

end Batch
end HaefligerThurston.TorusCalc
