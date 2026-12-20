import AffinePlotOrientation
import PrefixCubeSymmetry

/-!
# The group of oriented smooth lifts of torus diffeomorphisms

The group retains the integer deck translations. Its elements have
the two interfaces used by the Fourier arguments, a continuous chart
and an oriented smooth equivariant homeomorphism of the universal cover.
-/

noncomputable section
namespace HaefligerThurston.AffinePlot.Sheets
open Smooth Prefix
open scoped ContDiff

variable {ι : Type} [Fintype ι]

def Equivariant (f : Space ι → Space ι) :=
  ∀ v : Deck ι, ∀ x, f (v.val+x) = v.val + f x

lemma Equivariant.inv {f : Equiv.Perm (Space ι)} (h : Equivariant f) :
    Equivariant (fun x => f⁻¹ x) := by
  intro v x
  apply f.injective
  rw [h]
  exact (f.apply_symm_apply _).trans (congrArg (v.val + ·) (f.apply_symm_apply x).symm)

def liftGroup (ι : Type) [Fintype ι] : Subgroup (Equiv.Perm (Space ι)) where
  carrier := {g | ContDiff ℝ ∞ (fun x => g x) ∧ ContDiff ℝ ∞ (fun x => g⁻¹ x) ∧
    Equivariant g ∧ Positive g}
  one_mem' := ⟨contDiff_id,contDiff_id,fun _ _ => rfl,fun x => by
    change 0 < (fderiv ℝ id x).det
    rw [det_id]; exact zero_lt_one⟩
  mul_mem' := by
    rintro f g ⟨hf,hf',h,ho⟩ ⟨hg,hg',k,ko⟩
    refine ⟨hf.comp hg,by rw [mul_inv_rev]; exact hg'.comp hf',?_,ho.comp ko hf hg⟩
    intro v x
    rw [Equiv.Perm.mul_apply,k,h,Equiv.Perm.mul_apply]
  inv_mem' := by
    rintro f ⟨hf,hf',h,ho⟩
    exact ⟨hf',by rw [inv_inv]; exact hf,h.inv,
      ho.inv hf hf' (funext f.apply_symm_apply)⟩

abbrev Lifts (ι : Type) [Fintype ι] := ↥(liftGroup ι)

def action (g : Lifts ι) := fun x => g.val x

lemma action_one : action (1:Lifts ι) = id := rfl

lemma action_mul (g h : Lifts ι) : action (g*h) = action g ∘ action h := rfl

lemma action_inv (g : Lifts ι) (x : Space ι) : action g⁻¹ (action g x) = x :=
  g.val.symm_apply_apply x

lemma action_smooth (g : Lifts ι) : ContDiff ℝ ∞ (action g) := g.property.1

lemma action_deck (g : Lifts ι) : Equivariant (action g) := g.property.2.2.1

lemma action_positive (g : Lifts ι) : Positive (action g) := g.property.2.2.2

lemma chart (g : Lifts ι) : Torus.Chart (action g) :=
  ⟨(action_smooth g).continuous,action_deck g⟩

def asLift (g : Lifts ι) : Phase.Lift (Phase.standard ι) where
  h := ⟨g.val,(action_smooth g).continuous,(action_smooth g⁻¹).continuous⟩
  smooth := action_smooth g
  backward := action_smooth g⁻¹
  deck := action_deck g
  oriented x := (action_positive g x).le

lemma asLift_apply (g : Lifts ι) (x : Space ι) : (asLift g).h x = action g x := rfl

def displacement (g : Lifts ι) := action g - id

lemma regular (g : Lifts ι) : Torus.Regular (displacement g) := by
  refine ⟨(action_smooth g).sub contDiff_id,?_⟩
  intro v x
  rw [displacement,Pi.sub_apply,Pi.sub_apply,action_deck,id_eq,id_eq,add_sub_add_left_eq_sub]

end HaefligerThurston.AffinePlot.Sheets
