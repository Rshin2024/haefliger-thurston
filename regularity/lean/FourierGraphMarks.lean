import FourierGraphGrid
/-!
# Exterior equality of relative maps survives destination substitution exactly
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


def travel (p : X→Actual ι) (s t : X) (x : Ω ι) :=
  (p s * (p t)⁻¹).val x

def Same (E : Set (Ω ι)) (p q : X→Actual ι) :=
  ∀ x∈E, ∀ s t, travel p s t x = travel q s t x

variable {E : Set (Ω ι)} {p q : X→Actual ι}

lemma Same.refl (E : Set (Ω ι)) (p : X→Actual ι) : Same E p p :=
  fun _ _ _ _ => rfl

lemma Same.symm (h : Same E p q) : Same E q p :=
  fun _ e _ _ => (h _ e _ _).symm

lemma Same.trans {r : X→Actual ι} (h : Same E p q) (e : Same E q r) : Same E p r :=
  fun _ w _ _ => (h _ w _ _).trans (e _ w _ _)

lemma Same.pull (h : Same E p q) (u : Y→X) : Same E (p ∘ u) (q ∘ u) :=
  fun _ e _ _ => h _ e _ _

lemma Same.restrict {V : Set (Ω ι)} (h : Same E p q) (e : V ⊆ E) : Same V p q :=
  fun _ y => h _ (e y)

lemma Same.right (h : Same E p q) (a b : Actual ι) :
    Same E (fun t => p t*a) (fun t => q t*b) := by
  intro x e s t
  simpa [travel,mul_assoc] using h x e s t

lemma Same.action {V : Set (Ω ι)} (h : Same E p q)
    (g : X→Actual ι) (e : ∀ x∈V, ∀ t, ((g t)⁻¹).val x ∈ E) :
    Same V (fun t => g t*p t) (fun t => g t*q t) := by
  intro x hx s t
  have z := congrArg (g s).val (h _ (e x hx t) s t)
  simp only [travel,mul_inv_rev,mul_assoc]
  exact z

lemma inverse_travel (p : X→Actual ι) (s t : X) (x y : Ω ι) :
    travel p s t x=y ↔ ((p t)⁻¹).val x = ((p s)⁻¹).val y :=
  (p s).val.eq_symm_apply.symm

theorem Same.destination (h : Same E p q)
    (γ : Y→Ω ι→X) {u v : Y→Actual ι}
    (a : ∀ t, Fits (fun x => p (γ t x)) (u t))
    (b : ∀ t, Fits (fun x => q (γ t x)) (v t)) : Same E u v := by
  intro x hx s t
  let y := travel u s t x
  have c := (inverse_travel u s t x y).mp rfl
  rw [a t,a s] at c
  have d := (inverse_travel p (γ s y) (γ t x) x y).mpr c
  have k := (h x hx (γ s y) (γ t x)).symm.trans d
  symm
  apply (inverse_travel v s t x y).mpr
  rw [b t,b s]
  exact (inverse_travel q (γ s y) (γ t x) x y).mp k

lemma Same.norm {p q : Point n→Actual ι} (h : Same E p q) :
    ∀ x∈E, ∀ t, (normalizeAt p t).val x = (normalizeAt q t).val x :=
  fun _ e t => h _ e t (corner 0)

open Diagram.Grid

theorem Applied.agree {F H : Model ι X} {w : Fin (m+1)→Parameter (Ω ι) X}
    (u : Applied d A F w) (v : Applied d B H w) (h : Same E F.value H.value) :
    Same E (sample ((evaluation ι).substitute F) w) (sample ((evaluation ι).substitute H) w) :=
  h.destination (fun t x => Diagram.Grid.average (Diagram.Bary.ofWeights w t) x) u.exact v.exact

end HaefligerThurston.Fourier.Graph
