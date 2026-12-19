import HigherRealBarDivision
import HigherRealBarFinite
import HopfFiltered

/-!
# Integral comparison requires only the rational square

Every group model on a positive jet band has a bijective power map
for each positive integer. Thus the target primitivity part of the
bridge follows without any comparison theorem.
-/

noncomputable section
namespace HaefligerThurston
open IntegralBar Homogeneous

namespace Hopf.Model
variable {L G : Type} [LieRing L] [LieAlgebra ℚ L] [Group G] (M : Model L G)
include M

theorem powers (m : ℕ) (hm : 0 < m) : UniquePower G m := by
  have hm' : (m:ℚ) ≠ 0 := by positivity
  constructor
  · intro x y h
    obtain ⟨u,rfl⟩ := M.exp.surjective x
    obtain ⟨v,rfl⟩ := M.exp.surjective y
    change (M.exp u)^m = (M.exp v)^m at h
    rw [← M.exp_pow,← M.exp_pow] at h
    exact congrArg M.exp (smul_right_injective L hm' (M.exp.injective h))
  · intro x
    obtain ⟨u,rfl⟩ := M.exp.surjective x
    refine ⟨M.exp ((m:ℚ)⁻¹ • u),?_⟩
    change (M.exp _)^m = _
    rw [← M.exp_pow,smul_inv_smul₀ hm']

theorem primitive [Group.IsNilpotent G] (k : ℕ) : Primitive G k :=
  IntegralBar.primitive M.powers

end Hopf.Model

namespace Evaluation.Slots.Arity.Precision
open Hopf

variable {P : Precision} {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ}

theorem Level.primitive (L : P.Level) (ι : Type) [Fintype ι] [DecidableEq ι] (j k : ℕ) :
    Primitive (L.G ι j) k := by
  have : Group.IsNilpotent (L.G ι j) :=
    Band.nilpotent (L.stage ι j).model (by have := L.positive; omega)
  exact (L.stage ι j).model.primitive k

/-- Precisely the rational comparison squares on the used maps. -/
def Ladder.Rational (S : Ladder P) (ι : Type) [Fintype ι] [DecidableEq ι] (q : ℕ) : Prop :=
  ∀ i < q, Nonempty (Hopf.Comparison ((S.next i).lieStep ι (i+1))
    ((S.next i).step ι (i+1)) (i+1))

theorem Ladder.Rational.bridge {S : Ladder P} (h : S.Rational ι q) : S.Bridge ι q :=
  ⟨h,fun i _ => (S.level (i+1)).primitive ι _ _⟩

theorem Ladder.Rational.integral {S : Ladder P} (h : S.Rational ι q)
    (vanishing : S.CEZero ι q) (i : ℕ) (hi : i < q) :
    Hopf.induced ((S.next i).step ι (i+1)) (i+1) = 0 :=
  Ladder.integral h.bridge vanishing i hi

end Evaluation.Slots.Arity.Precision

namespace Width.Schedule
variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ} (S : Schedule ι q)

theorem rational_templates {N : ℕ} (hN : S.d 0 < N) (hq : q ≤ Fintype.card ι)
    (h : (S.ladder N).Rational ι q) :
    ∃ T : ((S.ladder N).tower ι).Sequence, T 0 = 0 ∧
      ∀ n < q, ((S.ladder N).tower ι).Equation T n :=
  S.templates hN hq h.bridge

end Width.Schedule
end HaefligerThurston
