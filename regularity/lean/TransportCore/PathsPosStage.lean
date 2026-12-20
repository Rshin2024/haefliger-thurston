import TransportCore.PathsPosWindow

/-!
# Stage data for positional correction

The old differential, projections, and a budget on individual old
terms precede all use of positions. A provisional term is an ordinary
face before choosing the finite splitting in its new degree.
-/

noncomputable section
namespace FiniteOrderTools.Paths.Pos
open Refinement Refinement.Tuples
open Finsupp (single singleAddHom)
open scoped Classical

variable {A X : Type} [AddCommGroup A] {i j k r q w D F R : ℕ} {z : A}

structure Stage (A : Type) [AddCommGroup A] where
  d : A →+ A
  part : ℕ → A →+ A
  reach : ℕ
  fee : ℕ
  item : ℕ → ℕ → A → Prop
  face : ℕ → ℕ → A → Prop
  relax : ∀ i r a, face i r a → item i r a
  exactPart : ∀ i r a, item i r a → ∀ j, part j a = if j=i then a else 0
  square : ∀ i r a, item i r a → d (d a) = 0
  bottom : ∀ i a, item i 0 a → d a = 0
  descend : ∀ i r a, item i (r+1) a →
    Terms (fun b => ∃ j, Near reach i j ∧ face j r b) fee (d a)
  split : ∀ i r, Splits (face i r) (item i r) fee

namespace Stage
variable (S : Stage A)

def jump (k : ℕ) := (S.part k).comp S.d

lemma jump_val (k : ℕ) (a : A) : S.jump k a = S.part k (S.d a) := rfl

lemma descend_all (e : S.item i r z) :
    Terms (fun b => ∃ j, Near S.reach i j ∧ S.face j (r-1) b) S.fee (S.d z) := by
  cases r with
  | zero => rw [S.bottom i z e];exact Terms.empty
  | succ r => exact S.descend _ _ _ e

lemma jump_zero (e : S.item i r z) (b : ¬ Near S.reach k i) : S.jump k z=0 := by
  rw [jump_val]
  apply AddMonoidHom.mem_ker.mp
  apply (S.descend_all e).mem
  rintro y ⟨j,h,a⟩
  apply AddMonoidHom.mem_ker.mpr
  have w : k ≠ j := fun q => b (q.symm ▸ h.symm)
  rw [S.exactPart _ _ _ (S.relax _ _ _ a),ite_eq_right w]

lemma jump_cost (e : S.item i (r+1) z) (k : ℕ) : Terms (S.face k r) S.fee (S.jump k z) := by
  rw [jump_val,← mul_one S.fee]
  apply (S.descend _ _ _ e).map
  rintro y ⟨j,_,b⟩
  rw [S.exactPart _ _ _ (S.relax _ _ _ b)]
  split
  · subst j;exact .single b
  exact Terms.empty

lemma project_all (e : Terms (fun a => ∃ j, S.item j r a) F z) (k : ℕ) :
    ∑ j ∈ window S.reach k, S.jump k (S.part j z) = S.jump k z := by
  induction e with
  | zero => simp
  | @single y b =>
    obtain ⟨i,t⟩ := b
    simp only [S.exactPart _ _ _ t,apply_ite (S.jump k),map_zero,Finset.sum_ite_eq']
    split
    · rfl
    · rename_i n;exact (S.jump_zero t (mt in_window.mpr n)).symm
  | neg _ ih => rw [map_neg];simp only [map_neg,Finset.sum_neg_distrib,ih]
  | add _ _ h k => simp only [map_add,Finset.sum_add_distrib,h,k]
  | enlarge _ _ ih => exact ih

lemma jump_sq (e : S.item i r z) (k : ℕ) :
    ∑ j ∈ window S.reach k, S.jump k (S.jump j z) = 0 := by
  simp only [S.jump_val]
  have a := (S.descend_all e).relax (S:=fun a => ∃ j, S.item j (r-1) a)
    (by rintro y ⟨j,_,b⟩;exact ⟨j,S.relax _ _ _ b⟩)
  exact (S.project_all a k).trans (by rw [S.jump_val,S.square _ _ _ e,map_zero])

abbrev Family (X A : Type) [AddCommGroup A] := ℕ → Row X A

def raw : (ℕ → A) →+ ℕ → A where
  toFun z k := ∑ i ∈ window S.reach k, S.jump k (z i)
  map_zero' := by funext;simp
  map_add' := by intros;funext;simp [Finset.sum_add_distrib]

def delta (X : Type) : Family X A →+ Family X A where
  toFun z k := ∑ i ∈ window S.reach k, vertical X (S.jump k) (z i)
  map_zero' := by funext;simp
  map_add' := by intros;funext;simp [Finset.sum_add_distrib]

lemma raw_eval (z : ℕ → A) (k : ℕ) :
    S.raw z k = ∑ i ∈ window S.reach k, S.jump k (z i) := rfl

lemma delta_eval (z : Family X A) (k : ℕ) :
    S.delta X z k = ∑ i ∈ window S.reach k, vertical X (S.jump k) (z i) := rfl

lemma delta_at (z : Family X A) (k : ℕ) (l : List X) :
    S.delta X z k l = S.raw (fun i => z i l) k := by
  rw [delta_eval,Finsupp.finsetSum_apply,raw_eval]
  exact Finset.sum_congr rfl fun i _ => vertical_eval _ _ _

end Stage
end FiniteOrderTools.Paths.Pos
