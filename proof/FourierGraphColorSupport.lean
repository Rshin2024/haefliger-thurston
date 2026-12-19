import FourierGraphColorPhysical
/-!
# Support of distinguished differences, invariant under independent constant right factors
-/
noncomputable section
namespace HaefligerThurston.Fourier.Graph
open HaefligerThurston.Smooth AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff

variable {ι : Type} [Fintype ι]

open AffinePlot Rapid
variable {X Y : Type} {n m k j r : ℕ} {d c ε : ℝ} {A B C : ℕ→ℝ}
  {p : Point n→Actual ι} {g : Point n→Lifts ι}
  {γ : Point m→Ω ι→Point n}

namespace Color
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Diagram.Grid
open scoped Diagram Classical
variable {κ κ' : Type} {E V W : Set (Ω ι)}

variable {z : Cycle ι κ} {F H : Palette ι κ (Fin (n+1))}

variable {a b : ι→ℝ} {ρ : ℝ} {w : (ι→ℤ)→κ} {h : 0<ρ} {e : ρ≤1/4}


def Equivalent (p q : Point n→Actual ι) := normalizeAt p=normalizeAt q

lemma equivalent_iff (p q : Point n→Actual ι) :
    Equivalent p q ↔ ∃ r : Actual ι, ∀ t, p t=q t*r := by
  constructor
  · intro h
    refine ⟨(q (corner 0))⁻¹ * p (corner 0),fun t => ?_⟩
    have h' := congrFun h t
    simp only [normalizeAt] at h'
    rw [←mul_assoc,←h',inv_mul_cancel_right]
  · rintro ⟨r,a⟩
    funext t
    simp only [normalizeAt,a,mul_inv_rev,←mul_assoc,mul_inv_cancel_right]

variable {P Q : Palette ι (Set ι) (Fin (n+1))}
    {d' : ℝ} {x : Wrapped a Sheet.color d A P} {y : Wrapped a Sheet.color d' B Q}

theorem Wrapped.strip (x : Wrapped a Sheet.color d A P) (y : Wrapped a Sheet.color d' B Q)
    (i : ι) (u : ∀ v, i∉v → Equivalent (plots P v) (plots Q v))
    (t : Point n) (z : Space ι) (hz : Sheet.inside a i z) : x.perm t z=y.perm t z :=
  x.same y t z (u _ (not_not.mpr hz))

theorem Wrapped.away (x : Wrapped a Sheet.color d A P) (y : Wrapped a Sheet.color d' B Q)
    (ha : ∀ i, a i∈Set.Ioc (-1:ℝ) 0) (u : ∀ v, v≠∅ → Equivalent (plots P v) (plots Q v))
    (t : Point n) (z : Space ι) (hz : (Fintype.card ι:ℝ)<‖z‖) : x.perm t z=y.perm t z :=
  x.same y t z (u _ (fun v => hz.not_ge (Sheet.core_bound a ha v)))

theorem Wrapped.compact (x : Wrapped a Sheet.color d A P) (y : Wrapped a Sheet.color d' B Q)
    (ha : ∀ i, a i∈Set.Ioc (-1:ℝ) 0) (u : ∀ v, v≠∅ → Equivalent (plots P v) (plots Q v))
    (t : Point n) : HasCompactSupport (⇑(x.perm t)-⇑(y.perm t)) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:Space ι) (Fintype.card ι))
  intro z hz
  rw [mem_closedBall_zero_iff] at hz
  rw [Pi.sub_apply,x.away y ha u t z (lt_of_not_ge hz),sub_self]

theorem Wrapped.compact_ratio (x : Wrapped a Sheet.color d A P) (y : Wrapped a Sheet.color d' B Q)
    (ha : ∀ i, a i∈Set.Ioc (-1:ℝ) 0) (u : ∀ v, v≠∅ → Equivalent (plots P v) (plots Q v))
    (t : Point n) : HasCompactSupport (⇑(x.perm t*(y.perm t)⁻¹)-id) := by
  let K := Metric.closedBall (0:Space ι) (Fintype.card ι)
  apply HasCompactSupport.intro ((isCompact_closedBall (0:Space ι) (Fintype.card ι)).image
    (y.smooth t).1.continuous)
  intro z hz
  let w := (y.perm t)⁻¹ z
  have hw : y.perm t w=z := Equiv.apply_symm_apply _ _
  have hh : w∉K := fun h => hz ⟨w,h,hw⟩
  have hl : (Fintype.card ι:ℝ)<‖w‖ := lt_of_not_ge fun b =>
    hh (mem_closedBall_zero_iff.mpr b)
  change x.perm t w - z=0
  rw [x.away y ha u t w hl,hw,sub_self]

end Color

end HaefligerThurston.Fourier.Graph
