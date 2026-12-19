import FourierGraphColorList
/-!
# Exact vanishing on a whole strip and on the common exterior, as identities of sums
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

namespace Source
variable {r : ℕ}

variable {a : ι→ℝ} {ρ : ℝ}

abbrev Sample (ι X : Type) [Fintype ι] := Σ n : ℕ, Point n → X → Space ι

def sampleAt (v : X→Space ι) (w : X→κ) (c : Source ι κ) : Sample ι X :=
  ⟨c.1,fun t x => action (Sheet.localLift (plots c.2 (w x)) t) (v x)⟩

def observe (v : X→Space ι) (w : X→κ) : Cycle ι κ →+ FreeAbelianGroup (Sample ι X) :=
  (FreeAbelianGroup.map (sampleAt v w)).comp (unpack ι κ)

lemma zero_on {l : κ'→κ} (h : z∈genuine (base ι κ)) (v : X→Space ι) (w : X→κ)
    (f : X→κ') (p : ∀ x, l (f x)=w x)
    (e : (Diagram.retainColors (act ι) l).pass z=0) :
    observe v w z=0 := by
  have k : w=l ∘ f := (funext p).symm
  subst w
  exact forget_zero h l e (fun c => FreeAbelianGroup.of (sampleAt v (l ∘ f) c))
    (fun c => FreeAbelianGroup.of (sampleAt v f c)) (fun _ => rfl)

def region (a : ι→ℝ) (V : Set (Space ι)) :=
  observe (Subtype.val : V→Space ι) (fun x => Sheet.color (Sheet.index a x))

abbrev other (ι : Type) := {u : Set ι // u ≠ ∅}

variable {s : Cycle ι (Set ι)}

theorem on_strip (h : s∈genuine (base ι (Set ι))) (a : ι→ℝ) (i : ι)
    (e : (Diagram.retainColors (act ι) (Subtype.val : Sheet.retained i→Set ι)).pass s=0) :
    region a {x | Sheet.inside a i x} s=0 :=
  zero_on h _ _ (fun x => ⟨Sheet.color (Sheet.index a x),not_not.mpr x.property⟩)
    (fun _ => rfl) e

theorem exterior (h : s∈genuine (base ι (Set ι))) (a : ι→ℝ)
    (e : (Diagram.retainColors (act ι) (Subtype.val : other ι→Set ι)).pass s=0) :
    region a {x | Sheet.color (Sheet.index a x) ≠ ∅} s=0 :=
  zero_on h _ _ (fun x => ⟨_,x.property⟩) (fun _ => rfl) e

theorem outside (h : s∈genuine (base ι (Set ι))) (ha : ∀ i, a i∈Set.Ioc (-1:ℝ) 0)
    (e : (Diagram.retainColors (act ι) (Subtype.val : other ι→Set ι)).pass s=0) :
    region a {x : Space ι | (Fintype.card ι:ℝ)<‖x‖} s=0 :=
  zero_on h _ _ (fun x => ⟨_,fun u =>
    (show (Fintype.card ι:ℝ)<‖x.val‖ from x.property).not_ge (Sheet.core_bound a ha u)⟩)
    (fun _ => rfl) e

def physical (a : ι→ℝ) :=
  observe (id : Space ι→Space ι) (fun x => Sheet.color (Sheet.index a x))

def plot (d : ℝ) (A : ℕ→ℝ) (n : ℕ)
    (x : FreeAbelianGroup (Sample ι (Space ι))) :=
  ∃ g : Point n→Equiv.Perm (Space ι),
    (∀ t, ContDiff ℝ ∞ (⇑(g t)) ∧ ContDiff ℝ ∞ (⇑(g t)⁻¹) ∧ Positive (⇑(g t))) ∧
    g (corner 0)=1 ∧ Gauge.Extension d A (fun t => ⇑(g t)-id) ∧
    x=.of ⟨n,fun t => ⇑(g t)⟩

theorem physical_terms [Nonempty ι] (u : Terms (Single E d A n) r s) (en : Enough d A)
    (q : Sheet.seam a ρ ⊆ E) (lo : d*faceCost A n 1≤1/4) (h : 0<ρ) (e : ρ≤1/4) :
    Terms (plot d (Sheet.charge a h e (faceCost A n)) n) (r*2^n) (physical a s) := by
  apply (list u en).change
    (FreeAbelianGroup.map (sampleAt (id : Space ι→Space ι) (fun x => Sheet.color (Sheet.index a x))))
  rintro _ ⟨F,v,_,rfl⟩
  obtain ⟨x⟩ := v.unwrap q lo h e Sheet.color
  refine ⟨x.perm,x.smooth,x.start,x.ext,?_⟩
  simp_rw [x.spec]
  rfl

end Source
end Color

end HaefligerThurston.Fourier.Graph
