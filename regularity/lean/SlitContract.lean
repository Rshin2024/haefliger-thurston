import SlitTilt
import ThinCompareContraction

/-!
# Passive contraction in a restricted strip

At weight a the passive homothety has ratio exp(-a). It acts
trivially on the first possible nonzero degree of the supported
group. All intermediate times preserve the profile.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.Profile
open Rapid Set Filter Real ThinArray.Internal Tail Tail.Bar
open ThinArray.Internal.Comparison (Length)

variable {I P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {a b : Weight I} {A : Profile I P} {p : ℕ}

theorem contraction (a : Weight I) (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] : Passive a (Length.path a.val P) :=
  (Length.full a).passive P

lemma keeps (A : Profile I P) (a : Weight I) {W : I → ℝ} (c : Clock W ℝ) :
    A.Preserves ((contraction a P).frame c) := by
  intro i u R z hz
  change exp (-a.val i * c.time i z.1) • z.2 ∈ _
  exact A.radial (exp_pos _).le (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (a.positive i).le) (c.range _ _).1)) _ hz

lemma keeps_end (A : Profile I P) (a : Weight I) :
    A.Preserves ((contraction a P).endpoint ℝ) := A.keeps a (atEnd a ℝ)

lemma endpoint (a : Weight I) (i : I) (z : ℝ × P) :
    (((contraction a P).endpoint ℝ) i).perm z = (z.1,exp (-a.val i) • z.2) := by
  change (z.1,exp (-a.val i * 1) • z.2) = _
  rw [mul_one]

variable [FiniteDimensional ℝ P]

def contract (A : Profile I P) (a : Weight I) : A.group a →* A.group a :=
  A.action ((contraction a P).motion ℝ) (A.keeps_end a)

theorem contraction_identity (hA : A.Realized) (hp : 0 < p)
    (low : ∀ b : Weight I, Vanishes (A.group b) p) (z : ReducedH (A.group a) p) :
    rmap (A.contract a) p z = z := by
  obtain ⟨b,V,u,rfl⟩ := stronger hp z
  let T : Track a b ℝ := ⟨V,1,norm_one⟩
  let L := ContinuousLinearMap.id ℝ ℝ
  have he := T.along L (contraction a P) (ContinuousLinearMap.norm_id_le) rfl
  exact invariance hA he ((contraction a P).motion ℝ) (A.keeps a (T.clock L))
    (A.keeps_end a) hp (low b) u

end HaefligerThurston.ThinArray.Slit.Profile
