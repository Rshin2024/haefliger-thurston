import FourierGraphColorSingle
/-!
# The actual Euclidean plots carried by one simultaneous palette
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


structure Wrapped (a : ι→ℝ) (w : (ι→ℤ)→κ) (d : ℝ) (A : ℕ→ℝ)
    (F : Palette ι κ (Fin (n+1))) where
  perm : Point n→Equiv.Perm (Space ι)
  spec : ∀ t, ⇑(perm t)=Sheet.paste a w (plots F) t
  smooth : ∀ t, ContDiff ℝ ∞ (⇑(perm t)) ∧ ContDiff ℝ ∞ (⇑(perm t)⁻¹) ∧ Positive (⇑(perm t))
  ext : Gauge.Extension d A (fun t => ⇑(perm t)-id)

theorem Good.unwrap [Nonempty ι] (u : Good E d A F) (q : Sheet.seam a ρ ⊆ E)
    (v : d*A 1 ≤ 1/4) (h : 0<ρ) (e : ρ≤1/4) (w : (ι→ℤ)→κ) :
    Nonempty (Wrapped a w d (Sheet.charge a h e A) F) := by
  obtain ⟨x,j,k,l⟩ := (u.sheets q v).unwrap h e w
  exact ⟨x,j,k,l⟩

lemma Wrapped.unique {d' : ℝ} (x : Wrapped a w d A F) (y : Wrapped a w d' B F) :
    x.perm=y.perm := by
  funext t
  exact Equiv.ext (congrFun ((x.spec t).trans (y.spec t).symm))

lemma Wrapped.change {d' : ℝ} (x : Wrapped a w d A F) (y : Wrapped b w d' B F)
    (t : Point n) (z : Space ι) :
    y.perm t (Sheet.change a b z)-Sheet.change a b z = x.perm t z-z := by
  rw [x.spec,y.spec,Sheet.deck_change]

lemma Wrapped.face {d' : ℝ} {D : ℕ→ℝ}
    (x : Wrapped a w d A F) (u : Fin (m+1)→Fin (n+1))
    (y : Wrapped a w d' B (F.pull u)) (g : Good E d D F)
    (q : Sheet.seam a ρ ⊆ E) (he : d*D 1 ≤ 1/8) (small : d*D 1 ≤ ρ)
    (t : Point m) (z : Space ι) :
    y.perm t (x.perm (bary (corner ∘ u) (corner 0)) z) =
      x.perm (bary (corner ∘ u) t) z := by
  have f : plots (F.pull u) = fun i => plots F i ∘ bary (corner ∘ u) :=
    funext (plots_pull F u)
  rw [y.spec,x.spec,x.spec,f]
  exact Sheet.face (g.sheets q (he.trans (by norm_num))) he small _ _ _ _

lemma Wrapped.start (x : Wrapped a w d A F) : x.perm (corner 0) = 1 := by
  apply Equiv.ext
  intro z
  rw [x.spec,Sheet.paste,Sheet.stitch,Sheet.localLift,normalizeAt,mul_inv_cancel]
  have hu : Tower.Mix.pick (1 : Actual ι)=1 := by
    apply (torus ι).selected_eq
    · intro y
      simp [action_one]
    · exact map_one _
  rw [hu,action_one];rfl

end Color

end HaefligerThurston.Fourier.Graph
