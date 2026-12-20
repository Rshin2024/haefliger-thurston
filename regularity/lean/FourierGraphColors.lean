import FourierGraphPatch
/-!
# Unambiguous short normalized lifts on all colors and their common collar
-/
noncomputable section
namespace HaefligerThurston.Fourier.Graph
open Smooth AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff

variable {ι : Type} [Fintype ι]

open AffinePlot Rapid
variable {X Y : Type} {n m k j r : ℕ} {d c ε : ℝ} {A B C : ℕ→ℝ}
  {p : Point n→Actual ι} {g : Point n→Lifts ι}
  {γ : Point m→Ω ι→Point n}

namespace Sheet
open Filter
variable {a b : ι→ℝ} {ρ : ℝ}
  {w : (ι→ℤ)→X} {G : X→Point n→Lifts ι}

open Tower
open Prefix.Torus (Near)

def localLift (p : Point n→Actual ι) := fun t => Mix.pick (normalizeAt p t)

lemma canonical (u : Smooth d A (normalizeAt p)) (h : d*A 1≤1/4) :
    Controlled d A (localLift p) ∧ ∀ t, (torus ι).ρ (localLift p t) = normalizeAt p t := by
  obtain ⟨g,hg,hv⟩ := u
  have e : localLift p=g := by
    funext t
    have hs : SmallLift (g t) := fun x =>
      ((Tame.size (g t) 1 x).value).trans ((hv.slice t 1).trans h)
    exact (torus ι).selected_eq hs (hg t)
  rw [e];exact ⟨hv,hg⟩

lemma lift_eq {f g : Lifts ι} (hf : SmallLift f) (hg : SmallLift g) (x : Space ι)
    (e : ((torus ι).ρ f).val (project x)=((torus ι).ρ g).val (project x)) :
    action f x = action g x := by
  have ht := (descend_project f x).symm.trans (e.trans (descend_project g x))
  let z : Deck ι := ⟨action f x-action g x,period_fiber ht⟩
  have he : ‖z.val‖<1 := by
    change ‖action f x-action g x‖ < _
    exact ((Near.trans hf (Near.symm hg)) x).trans_lt (by norm_num)
  exact sub_eq_zero.mp (congrArg Subtype.val (short_lattice z he))

structure Colors (a : ι→ℝ) (ρ d : ℝ) (A : ℕ→ℝ) (P : X→Point n→Actual ι) : Prop where
  small : d*A 1≤1/4
  each : ∀ i, Smooth d A (normalizeAt (P i))
  collar : ∀ i j, Same (seam a ρ) (P i) (P j)

namespace Colors
variable {P : X→Point n→Actual ι} (h : Colors a ρ d A P)
include h

lemma actors (i : X) : Controlled d A (localLift (P i)) :=
  (canonical (h.each i) h.small).1

lemma projects (i : X) (t : Point n) :
    (torus ι).ρ (localLift (P i) t)=normalizeAt (P i) t :=
  (canonical (h.each i) h.small).2 t

lemma short (i : X) (t : Point n) : SmallLift (localLift (P i) t) :=
  fun x => ((Tame.size _ _ x).value).trans (((h.actors i).slice t 1).trans h.small)

lemma agree (t : Point n) : Agree a ρ (fun i => action (localLift (P i) t)) := by
  intro x hx i j
  apply lift_eq (h.short i t) (h.short j t)
  rw [h.projects,h.projects]
  exact (h.collar i j).norm (project x) hx t

lemma increments (t : Point n) : Agree a ρ (fun i => displacement (localLift (P i) t)) :=
  fun x hx i j => congrArg (·-x) (h.agree t x hx i j)

end Colors

end Sheet

end HaefligerThurston.Fourier.Graph
