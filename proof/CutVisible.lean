import CutEdges
import WallMark

/-! Preservation of the augmentation used for resolving the paths. -/
noncomputable section
namespace HaefligerThurston.Cut
open Wall Paths Refinement Refinement.Tuples Finsupp Telescope
variable {I B A M N : Type} [Ring A] [AddCommGroup M] [AddCommGroup N]
    {D : DGA A} {L : Shape D} {h : I → ℕ} {n m k r : ℕ}
    {X : Matrix L h} {W : Left L M} {l : List B} {i : I}

def aug (D : DGA A) (I : Type) : (I →₀ A) →+ ℤ :=
  liftAddHom fun _ => D.e.toAddMonoidHom

lemma aug_one (D : DGA A) (i : I) (a : A) : aug D I (single i a) = D.e a :=
  liftAddHom_apply_single _ _ _

lemma aug_value (D : DGA A) (x : I →₀ A) : aug D I x = ∑ i∈x.support, D.e (x i) := by
  rw [each_sum x (aug D I)]
  exact Finset.sum_congr rfl fun i _ => aug_one D i (x i)

lemma aug_place {J : Type} (D : DGA A) (f : I → J) (x : I →₀ A) :
    aug D J (place f x) = aug D I x := by
  apply column_eq ((aug D J).comp (place f)) (aug D I)
  intro i _
  rw [AddMonoidHom.comp_apply,place_one,aug_one,aug_one]

lemma visible (B : Type) {keep : I → Prop} (v : Visible X keep) :
    Visible (resolved X B) (fun p => keep p.2) := by
  constructor
  · intro p e
    unfold height at e
    exact v.bottom _ (by omega)
  · exact fun a e => inherits v a e
  · rintro ⟨⟨b,l⟩,i⟩ e t
    rw [←aug_value]
    change l.length + h i = 1 at t
    cases l with
    | nil =>
      rw [single_row,aug_place,aug_value]
      exact v.aug i e (by simpa using t)
    | cons a l =>
      have r : l=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at t;omega)
      subst l
      rw [double_row _ _ _ _ (by simp only [List.length_cons,List.length_nil] at t;omega),
        map_sub,aug_one,aug_one,sub_self]

lemma marked (b : Mark X) (i : I) (e : h i=1) : aug D I (X.row i) = 0 := by
  rw [aug_value]
  apply Finset.sum_eq_zero
  intro j hj
  exact b.cycles i j (by have := low_iff.mp (X.small i) j hj;omega)

end HaefligerThurston.Cut
