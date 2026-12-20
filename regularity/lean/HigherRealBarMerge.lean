import EvaluationFaceAssoc
import HigherRealBarTower

/-! The normalized substitution group law respects all jet truncations.
Its unit and inverse follow before reduction, using the twist itself. -/

noncomputable section
namespace HaefligerThurston.Evaluation
open Hopf

variable {A ι : Type} [CommRing A] [Algebra ℚ A] [Fintype ι] [DecidableEq ι]
    {D : Chart ι A} {z : A} {n : ℕ}
    {U V U' V' : ι → A}

lemma Close.act (h : Close z n U U') (f : A) :
    Cong z n (HaefligerThurston.act D U f) (HaefligerThurston.act D U' f) :=
  Cong.sum fun j _ => (h j).mul (Cong.refl _ _ _)

lemma Close.twist (hz : Flat D z) (c : A) (h : Close z n U U') (k : Close z n V V') :
    Close z n (Evaluation.twist D c U V) (Evaluation.twist D c U' V') := by
  intro i
  simp only [Evaluation.twist,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact (((Cong.refl z n c).mul (Close.bracket hz h k i)).add
    ((h.act (D:=D) c).mul (k i))).sub ((k.act (D:=D) c).mul (h i))

lemma Close.branch (hz : Flat D z) (a c : A) (h : Close z n U U') (k : Close z n V V')
    (t : Term) : Close z n (Evaluation.branch D a c U V t) (Evaluation.branch D a c U' V' t) := by
  induction t with
  | first => exact h
  | second => exact k
  | bracket x y l r =>
    intro i
    exact (Cong.refl z n a).mul (Close.twist hz c l r i)

lemma Close.insert (hz : Flat D z) (a c : A) (h : Close z n U U') (k : Close z n V V')
    (ts : Terms) : Close z n (Evaluation.insert D a c ts U V) (Evaluation.insert D a c ts U' V') := by
  have he : Close z n (Evaluation.correction D a c U V ts)
      (Evaluation.correction D a c U' V' ts) := by
    induction ts with
    | nil => exact fun _ => Cong.refl _ _ _
    | cons t ts ih =>
      obtain ⟨q,x,y⟩ := t
      exact fun i => ((Close.branch hz a c h k (.bracket x y) i).smul q).add (ih i)
  exact fun i => ((h i).add (k i)).add (he i)

lemma Close.tree (hz : Flat D z) (a : A) (h : Close z n U U') (k : Close z n V V')
    (t : Term) : Close z n (Evaluation.tree D a U V t) (Evaluation.tree D a U' V' t) := by
  induction t with
  | first => exact h
  | second => exact k
  | bracket x y l r =>
    intro i
    exact (Cong.refl z n a).mul (Close.bracket hz l r i)

lemma Close.merge (hz : Flat D z) (a : A) (h : Close z n U U') (k : Close z n V V')
    (ts : Terms) : Close z n (Evaluation.merge D a ts U V) (Evaluation.merge D a ts U' V') := by
  have he : Close z n (Evaluation.extra D a U V ts) (Evaluation.extra D a U' V' ts) := by
    induction ts with
    | nil => exact fun _ => Cong.refl _ _ _
    | cons t ts ih =>
      obtain ⟨q,x,y⟩ := t
      exact fun i => ((Close.tree hz a h k (.bracket x y) i).smul q).add (ih i)
  exact fun i => ((h i).add (k i)).add (he i)

namespace Slots.Arity
variable (D : Chart ι A) (a c : A) (p : ι → A)

lemma twist_on_line (r s : ℚ) : twist D c (r • p) (s • p) = 0 := by
  have h : vfBracket D p p = 0 := funext fun i => sub_self _
  have ht (r : ℚ) : act D (r • p) c = r • act D p c := by
    simp only [act,Pi.smul_apply,smul_mul_assoc,Finset.smul_sum]
  rw [twist,vf_smul_left,vf_smul_right,h,smul_zero,smul_zero,smul_zero,zero_add,ht,ht]
  funext i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  simp only [Algebra.smul_def]
  ring

lemma branch_on_line (r s : ℚ) (t : Term) :
    ∃ k : ℚ, branch D a c (r • p) (s • p) t = k • p := by
  induction t with
  | first => exact ⟨r,rfl⟩
  | second => exact ⟨s,rfl⟩
  | bracket x y h k =>
    obtain ⟨u,hu⟩ := h
    obtain ⟨v,hv⟩ := k
    exact ⟨0,by rw [branch,hu,hv,twist_on_line,smul_zero,zero_smul]⟩

lemma insert_on_line (r s : ℚ) (ts : Terms) :
    insert D a c ts (r • p) (s • p) = (r+s) • p := by
  have h : Evaluation.correction D a c (r • p) (s • p) ts = 0 := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      obtain ⟨q,x,y⟩ := t
      obtain ⟨u,hu⟩ := branch_on_line D a c p r s x
      obtain ⟨v,hv⟩ := branch_on_line D a c p r s y
      rw [Evaluation.correction,branch,hu,hv,twist_on_line,smul_zero,smul_zero,ih,add_zero]
  rw [insert,h,add_zero,add_smul]

end Slots.Arity
end HaefligerThurston.Evaluation
