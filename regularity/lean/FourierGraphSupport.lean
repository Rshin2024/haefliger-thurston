import FourierGraphActors
/-!
# The distinguished sheet is compactly located and the zero strips factor through retained colors
-/
noncomputable section
namespace HaefligerThurston.Fourier.Graph
open Smooth AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff

variable {ι : Type} [Fintype ι]

open AffinePlot Rapid
variable {X Y : Type} {n m k j r : ℕ} {d ε : ℝ} {A B C : ℕ→ℝ}
  {p : Point n→Actual ι} {g : Point n→Lifts ι}
  {γ : Point m→Ω ι→Point n}

namespace Sheet
open Filter
variable {a b : ι→ℝ} {ρ : ℝ}
  {w : (ι→ℤ)→X} {G : X→Point n→Lifts ι}


def color (q : ι→ℤ) := {i | q i≠0}

def inside (a : ι→ℝ) (i : ι) (x : Space ι) := index a x i = 0

variable {P Q : Set ι→Point n→Actual ι} {x : Space ι} {i : ι}

omit [Fintype ι] in
lemma box (a : ι→ℝ) (i : ι) (x : Space ι) :
    inside a i x ↔ x i∈Set.Ico (a i) (a i+1) := by
  rw [inside,index,Int.floor_eq_iff,Int.cast_zero,Set.mem_Ico]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

lemma core_bound (a : ι→ℝ) (h : ∀ i, a i∈Set.Ioc (-1:ℝ) 0)
    (e : color (index a x) = ∅) : ‖x‖ ≤ Fintype.card ι := by
  have hx (i : ι) : inside a i x := by
    by_contra hv
    exact Set.notMem_empty i (e ▸ (show i∈color (index a x) from hv))
  apply le_trans _ (mul_one _).le
  apply Evaluation.vector_norm
  intro j
  rw [Real.norm_eq_abs,abs_le]
  have he := (box a j x).mp (hx j)
  constructor <;> linarith [(h j).1,(h j).2,he.1,he.2]

lemma away (a : ι→ℝ) (h : ∀ i, a i∈Set.Ioc (-1:ℝ) 0)
    (e : ∀ s, s≠∅ → P s=Q s)
    (x : Space ι) (hx : (Fintype.card ι:ℝ) < ‖x‖) (t : Point n) :
    paste a color P t x = paste a color Q t x := by
  have hv : color (index a x) ≠ ∅ := fun v => hx.not_ge (core_bound a h v)
  rw [paste,paste,stitch,stitch,e _ hv]

lemma compact_difference (a : ι→ℝ) (h : ∀ i, a i∈Set.Ioc (-1:ℝ) 0)
    (e : ∀ s, s≠∅ → P s=Q s) (t : Point n) :
    HasCompactSupport (paste a color P t - paste a color Q t) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:Space ι) (Fintype.card ι))
  intro x hx
  rw [mem_closedBall_zero_iff] at hx
  rw [Pi.sub_apply,away a h e _ (lt_of_not_ge hx),sub_self]

def retained (i : ι) := {u : Set ι // i∉u}

def onStrip (a : ι→ℝ) (i : ι) (p : retained i→Point n→Actual ι) (t : Point n)
    (x : {x : Space ι // inside a i x}) :=
  action (localLift (p ⟨color (index a x),not_not.mpr x.property⟩) t) x

lemma factor (a : ι→ℝ) (i : ι) (P : Set ι→Point n→Actual ι)
    (t : Point n) (x : {x : Space ι // inside a i x}) :
    paste a color P t x = onStrip a i (P ∘ Subtype.val) t x := rfl

lemma strip (e : ∀ v, i∉v → P v=Q v) (hx : inside a i x) (t : Point n) :
    paste a color P t x = paste a color Q t x := by
  have ht : i∉color (index a x) := not_not.mpr hx
  rw [paste,paste,stitch,stitch,e _ ht]

end Sheet

end HaefligerThurston.Fourier.Graph
