import PathsOutput

/-!
# The finite positioned differential and its stage projections

The full local expression at an old label is computed before
projecting to a destination stage. Removing the empty tuple turns the
auxiliary augmented formula into the ordinary position differential.
-/

noncomputable section
namespace HaefligerThurston.Paths.Pos
open Refinement Refinement.Tuples
open Finsupp (single singleAddHom liftAddHom liftAddHom_apply_single)
open scoped Classical

variable {X I M A B : Type} [AddCommGroup M] [AddCommGroup A] [AddCommGroup B]

def clear (X A : Type) [AddCommGroup A] : Row X A →+ Row X A :=
  AddMonoidHom.id _ - (singleAddHom []).comp (Finsupp.applyAddHom [])

lemma clear_val (u : Row X A) : clear X A u = u - single [] (u []) := rfl

def ordinary (X A : Type) [AddCommGroup A] := (clear X A).comp (pos X A)

lemma ordinary_val (u : Row X A) :
    ordinary X A u = pos X A u - single [] (pos X A u []) := rfl

lemma attach_empty (a : A) (z : Raw X) : attach a z [] = emptyWeight X z • a := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ h => rw [map_neg,Finsupp.neg_apply,map_neg,neg_smul,h]
  | add _ _ h k => rw [map_add,map_add,Finsupp.add_apply,add_smul,h,k]
  | of l =>
    change attach a (word l) [] = emptyWeight X (word l) • a
    cases l <;> simp [attach_word]

lemma ordinary_single (l : List X) (a : A) :
    ordinary X A (single l a) = attach a (Cube.ordinary X (word l)) := by
  rw [ordinary_val,pos_single,attach_empty,Cube.ordinary_val,Cube.aug_val,boundary_word,
    map_sub,map_zsmul,attach_word,Finsupp.smul_single]

lemma ordinary_attach (a : A) (z : Raw X) :
    ordinary X A (attach a z) = attach a (Cube.ordinary X z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ h => simp only [map_neg,h]
  | add _ _ h k => simp only [map_add,h,k]
  | of l =>
    change ordinary X A (attach a (word l)) = attach a (Cube.ordinary X (word l))
    rw [attach_word,ordinary_single]

lemma ordinary_sq (x : Row X A) : ordinary X A (ordinary X A x)=0 := by
  refine each_eq (v:=x) ((ordinary X A).comp (ordinary X A)) 0 ?_
  intro l _
  rw [AddMonoidHom.comp_apply,ordinary_single,ordinary_attach,Cube.ordinary_sq,map_zero,
    AddMonoidHom.zero_apply]

lemma ordinary_vertical (f : A →+ B) (x : Row X A) :
    vertical X f (ordinary X A x) = ordinary X B (vertical X f x) := by
  apply each_eq ((vertical X f).comp (ordinary X A)) ((ordinary X B).comp (vertical X f))
  intro l _
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,ordinary_single,vertical_single,
    ordinary_single,vertical_attach]

lemma vertical_compose (f : A →+ B) (g : M →+ A) (z : Row X M) :
    vertical X (f.comp g) z = vertical X f (vertical X g z) := by
  ext l;rw [vertical_eval,vertical_eval,vertical_eval];rfl

def step (X : Type) (d : A →+ A) :=
  ordinary X A + (Stage.orient X A).comp (vertical X d)

lemma step_single (d : A →+ A) (l : List X) (a : A) :
    step X d (single l a) = attach a (Cube.ordinary X (word l)) +
      sign _ (l.length+1) (single l (d a)) := by
  rw [step,AddMonoidHom.add_apply,ordinary_single,AddMonoidHom.comp_apply,
    vertical_single,Stage.orient_one]

lemma orient_clear (x : Row X A) :
    clear X A (Stage.orient X A x) = Stage.orient X A (clear X A x) := by
  apply each_eq ((clear X A).comp (Stage.orient X A)) ((Stage.orient X A).comp (clear X A))
  intro l _
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Stage.orient_one,sign_natural,clear_val]
  cases l with
  | nil => rw [Finsupp.single_eq_same,sub_self,map_zero,map_zero]
  | cons y ys =>
    rw [Finsupp.single_eq_of_ne (by simp : ([]:List X) ≠ y::ys),Finsupp.single_zero,sub_zero,
      Stage.orient_one]

lemma orient_ordinary (x : Row X A) :
    ordinary X A (Stage.orient X A x) = -Stage.orient X A (ordinary X A x) := by
  rw [ordinary,AddMonoidHom.comp_apply,Stage.orient_anti,map_neg,orient_clear,
    AddMonoidHom.comp_apply]

lemma step_square (d : A →+ A) (x : Row X A)
    (e : ∀ l, d (d (x l)) = 0) : step X d (step X d x) = 0 := by
  have a : vertical X d (vertical X d x) = 0 := by
    apply Finsupp.ext
    intro l;rw [vertical_eval,vertical_eval,e,Finsupp.zero_apply]
  simp only [step,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,map_add,ordinary_sq,
    orient_ordinary,ordinary_vertical,Stage.orient_vertical,a,map_zero,zero_add,add_zero,
    add_neg_cancel]

namespace Stage
variable (S : Stage A)

lemma boundary_local (x : Family Address A)
    (e : ∀ k i, vertical Address (S.part k) (x i) = if k=i then x i else 0) (k : ℕ) :
    S.boundary x k = ∑ i ∈ window S.reach k, vertical Address (S.part k)
      (step Address S.d (x i)) := by
  have sum : ∑ i ∈ window S.reach k, vertical Address (S.part k) (ordinary Address A (x i)) =
      ordinary Address A (x k) := by
    rw [Finset.sum_eq_single_of_mem k (in_window.mpr (Near.self _ _))]
    · rw [ordinary_vertical,e,ite_eq_left rfl]
    intro i _ h
    rw [ordinary_vertical,e,ite_eq_right h.symm,map_zero]
  simp only [step,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,map_add,
    Finset.sum_add_distrib,sum,orient_vertical]
  rw [←map_sum]
  simp only [← vertical_compose]
  change _ = ordinary Address A (x k) + orient Address A (S.delta Address x k)
  rw [boundary,total_eval,Pi.sub_apply,Pi.add_apply,turn_eval,faces_eval,place,erase,
    faces_eval,ordinary_val]
  abel

lemma Mixed.projection {S : Stage A} {n R D : ℕ} {M : ℕ → ℕ} {x : Family Address A}
    (e : S.Mixed n R D M x) (k i : ℕ) :
    vertical Address (S.part k) (x i) = if k=i then x i else 0 := by
  apply Finsupp.ext
  intro l
  rw [vertical_eval]
  split
  · rename_i h
    obtain ⟨_,g⟩ := e.row i l
    have a : x i l ∈ (S.part k - AddMonoidHom.id _).ker := by
      apply g.mem
      intro z hz
      rw [AddMonoidHom.mem_ker,AddMonoidHom.sub_apply,S.exactPart _ _ _ hz,ite_eq_left h,
        AddMonoidHom.id_apply,sub_self]
    exact sub_eq_zero.mp a
  · rename_i h
    exact (e.row i l).choose_spec.mem (S.part k).ker
      (fun _ e => AddMonoidHom.mem_ker.mpr ((S.exactPart _ _ _ e k).trans (ite_eq_right h)))

end Stage
end HaefligerThurston.Paths.Pos
