import FourierLifts
/-!
# Right-equivariant evaluation of a group-valued field by its inverse graph
-/
noncomputable section
namespace HaefligerThurston.Fourier.Graph
open Smooth AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff

variable {ι : Type} [Fintype ι]

abbrev Ω (ι : Type) := UnitAddTorus ι

def Fits (u : Ω ι → Actual ι) (g : Actual ι) :=
  ∀ x, (g⁻¹).val x = ((u x)⁻¹).val x

def eval (u : Ω ι → Actual ι) : Actual ι :=
  if h : ∃ g, Fits u g then h.choose else u 0

variable {u : Ω ι → Actual ι} {g h : Actual ι}

lemma Fits.unique (a : Fits u g) (b : Fits u h) : g=h := by
  apply inv_injective
  apply Subtype.ext
  exact Equiv.ext (fun x => (a x).trans (b x).symm)

lemma Fits.mul (e : Fits u g) (a : Actual ι) :
    Fits (fun x => u x*a) (g*a) := by
  intro x
  rw [mul_inv_rev,mul_inv_rev]
  exact congrArg (a⁻¹).val (e x)

lemma eval_of (a : Fits u g) : eval u = g := by
  have h : ∃ g, Fits u g := ⟨_,a⟩
  rw [eval,dite_eq_left h];exact h.choose_spec.unique a

lemma inverse (a : ∃ g, Fits u g) (x : Ω ι) :
    ((eval u)⁻¹).val x = ((u x)⁻¹).val x := by
  obtain ⟨g,h⟩ := a
  rw [eval_of h];exact h x

@[simp] theorem constant (a : Actual ι) : eval (fun _ : Ω ι => a) = a :=
  eval_of (fun _ => rfl)

theorem right (u : Ω ι → Actual ι) (a : Actual ι) :
    eval (fun x => u x*a) = eval u*a := by
  by_cases h : ∃g, Fits u g
  · obtain ⟨g,e⟩ := h
    rw [eval_of (e.mul a),eval_of e]
  have e : ¬∃g, Fits (fun x => u x*a) g := by
    rintro ⟨g,b⟩
    have d := b.mul a⁻¹
    simp only [mul_inv_cancel_right] at d
    exact h ⟨_,d⟩
  rw [eval,dite_eq_right e,eval,dite_eq_right h]

end HaefligerThurston.Fourier.Graph
