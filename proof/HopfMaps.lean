import HopfFiltered
import JetConclusion

/-!
# From the stage Lie maps to the corresponding group homomorphisms

At any finite precision a single bracket polynomial may be used at all
four groups by truncating at the largest of their nilpotence classes.
The coefficients, the group models and the validity of their polynomial
multiplication formula are still inputs.
-/

noncomputable section
namespace HaefligerThurston.Hopf

variable {L M P : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [LieRing P] [LieAlgebra ℚ P] {A B C : Type} [Group A] [Group B] [Group C]

lemma eval_hom (f : L →ₗ⁅ℚ⁆ M) (x y : L) (t : Term) :
    f (t.eval x y) = t.eval (f x) (f y) := by
  induction t with
  | first | second => rfl
  | bracket u v hu hv => rw [Term.eval, Term.eval, f.map_lie, hu, hv]

lemma correction_hom (f : L →ₗ⁅ℚ⁆ M) (x y : L) (ts : Terms) :
    f (correction x y ts) = correction (f x) (f y) ts := by
  induction ts with
  | nil => exact map_zero f
  | cons t ts ih =>
    obtain ⟨c,u,v⟩ := t
    rw [correction,correction,map_add,map_smul,f.map_lie,eval_hom,eval_hom,ih]

lemma law_hom (f : L →ₗ⁅ℚ⁆ M) (x y : L) (ts : Terms) :
    f (law ts x y) = law ts (f x) (f y) := by
  rw [law,law,map_add,map_add,correction_hom]

/-- A stage using the specified common Lie polynomial. -/
structure Stage (ts : Terms) (L A : Type) [LieRing L] [LieAlgebra ℚ L] [Group A] where
  exp : L ≃ A
  product : ∀ x y, exp (law ts x y) = exp x * exp y

namespace Stage
variable {ts : Terms} (X : Stage ts L A) (Y : Stage ts M B) (Z : Stage ts P C)

def model : Model L A := ⟨X.exp,ts,X.product⟩

def map (f : L →ₗ⁅ℚ⁆ M) : A →* B :=
  MonoidHom.mk' (fun a => Y.exp (f (X.exp.symm a))) (by
    intro a b
    obtain ⟨x,rfl⟩ := X.exp.surjective a
    obtain ⟨y,rfl⟩ := X.exp.surjective b
    rw [← X.product, X.exp.symm_apply_apply, X.exp.symm_apply_apply,
      X.exp.symm_apply_apply, law_hom, Y.product])

@[simp] lemma map_exp (f : L →ₗ⁅ℚ⁆ M) (x : L) : X.map Y f (X.exp x) = Y.exp (f x) := by
  change Y.exp (f (X.exp.symm (X.exp x))) = _
  rw [X.exp.symm_apply_apply]

lemma map_comp (f : L →ₗ⁅ℚ⁆ M) (g : M →ₗ⁅ℚ⁆ P) :
    (Y.map Z g).comp (X.map Y f) = X.map Z (g.comp f) := by
  apply MonoidHom.ext
  intro a
  obtain ⟨x,rfl⟩ := X.exp.surjective a
  rw [MonoidHom.comp_apply,map_exp,map_exp,map_exp]
  rfl

end Stage

open Sharp

/-- Arity j, collar parameter s and half-open weight band [a,N). -/
abbrev Jet (ι : Type) [Fintype ι] [DecidableEq ι] (j : ℕ) (s : ℝ) (a N : ℕ) :=
  (Laurent.grading ((Width.system ι).region (Fin j × ι) s)).Slice a N (Int.natCast_nonneg a)

variable (ι : Type) [Fintype ι] [DecidableEq ι] {s t : ℝ}

abbrev first (hs : 0 ≤ s) (h : s < t) (N : ℕ) :
    Jet ι 1 s 4 (N+1) →ₗ⁅ℚ⁆ Jet ι 1 t 2 (N+1) :=
  projected ((Width.system ι).inclusion (Fin 1 × ι) hs h)
    (show (2:ℕ) ≤ 4 by decide) (le_refl (N+1))

abbrev second (hs : 0 ≤ s) (h : s < t) (N : ℕ) :
    Jet ι 2 s 2 (N+1) →ₗ⁅ℚ⁆ Jet ι 2 t 1 N :=
  projected ((Width.system ι).inclusion (Fin 2 × ι) hs h)
    (show (1:ℕ) ≤ 2 by decide) (show N ≤ N+1 by omega)

end HaefligerThurston.Hopf
