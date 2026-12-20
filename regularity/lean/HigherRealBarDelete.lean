import HigherRealBar

/-!
# The augmented homogeneous coboundary

Lengths count vertices. The differential from length zero is the
augmentation. We use arbitrary abelian coefficients, with trivial action.
-/

noncomputable section
namespace HaefligerThurston.Homogeneous

abbrev Vec (X : Type) (n : ℕ) := Fin n → X
abbrev C (X A : Type) (n : ℕ) := Vec X n → A

variable {X Y Z A : Type} [AddCommGroup A] {n : ℕ}

def pull (u : X → Y) : C Y A n →+ C X A n :=
  { toFun := fun f v => f (u ∘ v)
    map_zero' := rfl
    map_add' := by intros; rfl }

def ins (x : X) : C X A (n+1) →+ C X A n :=
  { toFun := fun f v => f (Fin.cons x v)
    map_zero' := rfl
    map_add' := by intros; rfl }

def δ : C X A n →+ C X A (n+1) :=
  { toFun := fun f v => ∑ i : Fin (n+1), (-1:ℤ)^i.val • f (v ∘ i.succAbove)
    map_zero' := by ext v; simp
    map_add' := by intros; ext v; simp [smul_add, Finset.sum_add_distrib] }

lemma δ_apply (f : C X A n) (v : Vec X (n+1)) :
    δ f v = ∑ i : Fin (n+1), (-1:ℤ)^i.val • f (v ∘ i.succAbove) := rfl

lemma pull_apply (u : X → Y) (f : C Y A n) (v : Vec X n) :
    pull u f v = f (u ∘ v) := rfl

lemma ins_apply (x : X) (f : C X A (n+1)) (v : Vec X n) :
    ins x f v = f (Fin.cons x v) := rfl

lemma pull_pull (u : X → Y) (v : Y → Z) (f : C Z A n) :
    pull u (pull v f) = pull (v ∘ u) f := rfl

@[simp] lemma pull_id (f : C X A n) : pull id f = f := rfl

lemma δ_pull (u : X → Y) (f : C Y A n) : δ (pull u f) = pull u (δ f) := rfl

lemma map_cons (u : X → Y) (x : X) (v : Vec X n) :
    u ∘ Fin.cons x v = Fin.cons (u x) (u ∘ v) := by
  ext i
  cases i using Fin.cases <;> simp

lemma ins_pull (x : X) (u : X → Y) (f : C Y A (n+1)) :
    ins x (pull u f) = pull u (ins (u x) f) := by
  ext v; rw [ins_apply, pull_apply, map_cons]; rfl

lemma ins_ext {f g : C X A (n+1)} (h : ∀ x, ins x f = ins x g) : f = g := by
  ext v
  have he := congrFun (h (v 0)) (Fin.tail v)
  simpa [ins_apply] using he

lemma δ_empty (f : C X A 0) (v : Vec X 1) (e : Vec X 0) : δ f v = f e := by
  rw [δ_apply,Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    Fin.val_zero, pow_zero, one_smul]
  exact congrArg f (Subsingleton.elim _ _)

lemma ins_δ_zero (x : X) (f : C X A 0) : ins x (δ f) = f := by
  ext e; exact δ_empty _ _ _

lemma ins_δ (x : X) (f : C X A (n+1)) : ins x (δ f) = f - δ (ins x f) := by
  ext v
  rw [ins_apply,δ_apply,Fin.sum_univ_succ, Pi.sub_apply, δ_apply,sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero, Fin.val_succ,
    Fin.cons_comp_succ_succAbove, pow_succ, mul_neg_one, neg_smul]
  rfl

lemma square (f : C X A n) : δ (δ f) = 0 := by
  induction n with
  | zero =>
    apply ins_ext
    intro x
    rw [ins_δ, ins_δ_zero, sub_self, map_zero]
  | succ n ih =>
    apply ins_ext
    intro x
    rw [ins_δ, ins_δ, map_sub, ih, sub_zero, sub_self, map_zero]

end HaefligerThurston.Homogeneous
