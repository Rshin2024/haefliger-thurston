import FourierVerticalBounds
import FourierVerticalRoute
/-!
# A globally bounded radial two-parameter increment vanishing on the entire diagonal
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

open FiniteSlot
abbrev FinPlot (ι : Type) [Fintype ι] (n : ℕ) := FiniteSlot.Plot (Space ι) n
variable {f g : FinPlot ι n}

namespace Radial

abbrev Box (n : ℕ) := (ℝ × ℝ) × Param n
def cut (n : ℕ) : ContDiffBump (0:Box n) := ⟨1,2,by norm_num,by norm_num⟩

lemma cut_one (s t : Tick) (p : Point n) : cut n ((s.val,t.val),p.val)=1 := by
  apply (cut n).one_of_mem_closedBall
  rw [mem_closedBall_zero_iff,Prod.norm_def,Prod.norm_def]
  exact max_le (max_le (by rw [Real.norm_eq_abs,abs_of_nonneg s.property.1];exact s.property.2)
    (by rw [Real.norm_eq_abs,abs_of_nonneg t.property.1];exact t.property.2)) (point_bound p)

def direction (n : ℕ) (L : ℝ × ℝ→L[ℝ]ℝ) (q : Box n) :=
  cut n q • ((1-L q.1) • (AffinePlot.last n).val + L q.1 • q.2)

lemma bounded (n : ℕ) (L : ℝ × ℝ→L[ℝ]ℝ) : Bounded (direction n L) := by
  have e : ContDiff ℝ ∞ (fun q : Box n => L q.1) := L.contDiff.comp contDiff_fst
  exact Bounded.compact ((cut n).contDiff.smul (((contDiff_const.sub e).smul contDiff_const).add
    (e.smul contDiff_snd))) (cut n).hasCompactSupport.smul_right

theorem extension (f : FinPlot ι n) :
    ∃ U : Box n × Space ι→Space ι, Bounded U ∧
    (∀ t p z, U (((t,t),p),z)=0) ∧
    ∀ s t : Tick, ∀ p : Point n, ∀ z,
      U (((s.val,t.val),p.val),z) = travel f.val (route s p) (route t p) z-z := by
  obtain ⟨F,hF,u⟩ := f.valid
  let P := direction n (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let Q := direction n (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have v := (reparam hF (bounded n (ContinuousLinearMap.fst ℝ ℝ ℝ))).mul
    (reparam hF (bounded n (ContinuousLinearMap.snd ℝ ℝ ℝ))).inv
  refine ⟨_,v.forward,?_,?_⟩
  · intro t p z
    change F (P ((t,t),p)) ((F (P ((t,t),p))).symm z)-z=0
    rw [Equiv.apply_symm_apply,sub_self]
  intro s t p z
  change F (P ((s.val,t.val),p.val)) ((F (Q ((s.val,t.val),p.val))).symm z)-z=_
  have b : P ((s.val,t.val),p.val)=(route s p).val :=
    by unfold P;rw [direction,cut_one,one_smul];rfl
  have c : Q ((s.val,t.val),p.val)=(route t p).val :=
    by unfold Q;rw [direction,cut_one,one_smul];rfl
  rw [b,c,u,u];rfl

def embedding (ι : Type) [Fintype ι] (n : ℕ) : Param n × Space ι →L[ℝ] Box n × Space ι :=
  (ContinuousLinearMap.inr ℝ (ℝ×ℝ) (Param n)).prodMap (ContinuousLinearMap.id ℝ (Space ι))

lemma embedding_small (ι : Type) [Fintype ι] (n : ℕ) : ‖embedding ι n‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  change ‖(((0:ℝ × ℝ),z.1),z.2)‖ ≤ 1*‖z‖
  rw [Prod.norm_def,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),one_mul,Prod.norm_def z]

end Radial

end HaefligerThurston.Fourier.Vertical
