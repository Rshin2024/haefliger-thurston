import FourierUpgrade
/-!
# Concrete raw input conditions for the higher-precision comparison

To recover order r use the original clock with comparison precision
(r+1)N. The raw displacement is projected onto the same cube H before
forming any representative. At r=1 this is the double-precision tail
condition on the raw lifts.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Upgrade
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets

def order (n r : ℕ) := n+(n+2)*r
lemma order_eq (n r : ℕ) : order n r+2 = (n+2)*(r+1) := by unfold order;ring
lemma order_ge (n r : ℕ) : n ≤ order n r := Nat.le_add_right _ _

def auxPower (ι : Type) [Fintype ι] [DecidableEq ι] (n k r : ℕ) :=
  exponent ι n ^ (k+1) + (uniform_start ι (order n r)).choose

def clockPower (ι : Type) [Fintype ι] [DecidableEq ι] (n k r : ℕ) :=
  auxPower ι n k r * exponent ι (order n r) ^ (2^k+1)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n k r : ℕ}
    {G : Type} [Monoid G] {s : Schedule ι H n} {π : Projection ι G}
    {g : G} {raw : Set G} {f : Lifts ι}

lemma aux_ge (ι : Type) [Fintype ι] [DecidableEq ι] (n k r : ℕ) : 1 ≤ auxPower ι n k r :=
  (Nat.one_le_pow _ _ (exponent_pos ι n)).trans (Nat.le_add_right _ _)

lemma original_le (s : Schedule ι H n) (k r : ℕ) : s.R ≤ s.R^auxPower ι n k r :=
  le_self_pow₀ (by linarith [s.limits.large]) (Nat.ne_of_gt (aux_ge ι n k r))

def auxiliary (s : Schedule ι H n) (k r : ℕ) : Schedule ι H (order n r) where
  t := s.t
  h := H.val
  R := s.R^auxPower ι n k r
  sym := s.sym
  limits := ⟨s.pos,s.unit,H.property,le_rfl,
    s.limits.allowance.trans (original_le s k r),s.limits.large.trans (original_le s k r)⟩

lemma auxiliary_live (hs : s.t*s.R^clockPower ι n k r ≤ 1) :
    Compatible s k (auxiliary s k r) := by
  refine ⟨order_ge n r,rfl,rfl,?_,?_⟩
  · exact pow_le_pow_right₀ (by linarith [s.limits.large]) (Nat.le_add_right _ _)
  · unfold clockPower at hs
    rw [pow_mul] at hs
    exact hs

structure Precise (s : Schedule ι H n) (r : ℕ) (f : Lifts ι) : Prop where
  small : Near (s.t*s.R) (action f) id
  tail : Near (s.t^((n+2)*(r+1))*s.R) (AffinePlot.Sheets.displacement f)
    (select H.val (AffinePlot.Sheets.displacement f))
  high : torusGauge f (r+1) ≤ s.R

def Raw (s : Schedule ι H n) (π : Projection ι G) (raw : Set G) (r : ℕ) :=
  ∀ g ∈ raw, ∃ f : Lifts ι, π.ρ f = g ∧ Precise s r f

def normalized (s : Schedule ι H n) (f : Lifts ι) :=
  s.t⁻¹ • select H.val (AffinePlot.Sheets.displacement f)

namespace Precise
variable (u : Precise s r f)
include u

lemma bound (i : ι) (m : ι → ℤ) : ‖modes (normalized s f) i m‖ ≤ s.R := by
  rw [normalized,modes_scale,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr s.pos.le)]
  exact (mul_le_mul_of_nonneg_left (select_mon H.val u.small.small i m)
    (inv_nonneg.mpr s.pos.le)).trans_eq (inv_mul_cancel_left₀ s.pos.ne' _)

lemma near : Near (s.t^(order n r+2)*s.R) (action f) (id+s.t • normalized s f) := by
  intro x
  rw [normalized,smul_inv_smul₀ s.pos.ne',Pi.add_apply,←sub_sub,order_eq]
  exact u.tail x

lemma traced (π : Projection ι G) (k : ℕ) :
    Traced (auxiliary s k r) π 0 (π.ρ f) := by
  have hl : Graded.Range s.t H.val H.val s.R :=
    ⟨s.pos,s.unit,H.property,le_rfl,s.limits.allowance,s.limits.large⟩
  have hc : Cube H.val (normalized s f) :=
    Taylor.scalar_cube (select_cube (zero_le_one.trans H.property) _) _
  have h := ((uniform_start ι (order n r)).choose_spec _ _ _ _ hl _ _ hc u.bound u.near).1
  have ok := effective_nominal h.toEffective (grades_out _ _)
  let x : F ι H (order n r) := ⟨_,ok⟩
  refine ⟨f,rfl,x,?_⟩
  rw [Schedule.Link,Schedule.rad_zero,Schedule.bound_zero]
  exact Graded.enlarge s.pos.le (pow_le_pow_right₀ (by linarith [s.limits.large])
    (Nat.le_add_left _ _)) h

end Precise

lemma Raw.initial (u : Raw s π raw r) (k : ℕ) : ∀ g ∈ raw, Traced (auxiliary s k r) π 0 g := by
  intro g hg
  obtain ⟨f,rfl,hf⟩ := u g hg
  exact hf.traced π k

lemma Raw.inputs (u : Raw s π raw r) : InputBound π raw (r+1) s.R s.R := by
  intro g hg
  obtain ⟨f,rfl,hf⟩ := u g hg
  exact ⟨f,rfl,(Tame.gauge_mono f (by omega : 1≤r+1)).trans hf.high,hf.high⟩

theorem upgraded [Nonempty ι] (e : s.Live (k+1)) (hs : s.t*s.R^clockPower ι n k r ≤ 1)
    (u : Raw s π raw r) (p : s.Principal π (k+1) g) (w : s.Word π raw k g) :
    Rapid.Size (action (π.selected g) - omega (Stage.field s.t (π.sectionAt H n s.t g))) r
      (s.t^(n+2) * budget s k r (auxiliary s k r) s.R s.R) :=
  accurate e (auxiliary_live hs) (order_eq n r) (by linarith [s.limits.large])
    u.inputs (u.initial k) p w

end HaefligerThurston.Fourier.Upgrade
