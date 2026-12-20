import TransportCore.DiagramForget

/-!
# Graded left coefficients on an arbitrary Wall matrix

The ambient module can be shared by all objects. The right module is
free on the object set I, which can be infinite. Every input column
and every individual row have finite support.
-/

noncomputable section
namespace FiniteOrderTools.Paths
open Wall Refinement Finsupp

variable {A M I : Type} [Ring A] [AddCommGroup M] {D : DGA A}

structure Left (L : Shape D) (M : Type) [AddCommGroup M] where
  d : M →+ M
  grade : ℕ → AddSubgroup M
  act : A →+ M →+ M
  unit : ∀ z, act 1 z = z
  assoc : ∀ a b z, act (a*b) z = act a (act b z)
  square : ∀ z, d (d z) = 0
  leibniz : ∀ a z, d (act a z) = act (D.d a) z + act (D.s a) (d z)
  bottom : ∀ {z}, z ∈ grade 0 → d z = 0
  down : ∀ {n z}, z ∈ grade (n+1) → d z ∈ grade n
  product : ∀ {n m a z}, a ∈ L.grade n → z ∈ grade m → act a z ∈ grade (n+m)

namespace Left
variable {L : Shape D} (W : Left L M) {h : I → ℕ} {n k : ℕ}

def put (i : I) : A →+ M →+ (I →₀ M) where
  toFun a := (singleAddHom i).comp (W.act a)
  map_zero' := by ext z; simp
  map_add' := by intros;ext z; simp

def attach : (I →₀ A) →+ M →+ (I →₀ M) := liftAddHom W.put

lemma attach_single (i : I) (a : A) (z : M) :
    W.attach (single i a) z = single i (W.act a z) := by
  rw [attach,liftAddHom_apply_single];rfl

lemma attach_apply (v : I →₀ A) (z : M) (i : I) :
    W.attach v z i = W.act (v i) z := by
  induction v using Finsupp.induction with
  | zero => simp
  | single_add j a v _ _ ih =>
    rw [map_add,AddMonoidHom.add_apply,add_apply,attach_single,ih,add_apply,map_add,
      AddMonoidHom.add_apply]
    by_cases e : i = j
    · subst i;rw [single_eq_same,single_eq_same]
    · rw [single_eq_of_ne e,single_eq_of_ne e,map_zero,
        AddMonoidHom.zero_apply]

def run (X : Matrix L h) : (I →₀ M) →+ (I →₀ M) :=
  liftAddHom (fun i => (singleAddHom i).comp ((sign M (h i)).comp W.d) +
    W.attach (X.row i))

lemma run_single (X : Matrix L h) (i : I) (z : M) :
    W.run X (single i z) =
      single i (sign M (h i) (W.d z)) + W.attach (X.row i) z := by
  rw [run,liftAddHom_apply_single];rfl

def slot (h : I → ℕ) (n : ℕ) (i : I) : AddSubgroup M :=
  if h i ≤ n then W.grade (n-h i) else ⊥

def totalGrade (h : I → ℕ) (n : ℕ) : AddSubgroup (I →₀ M) where
  carrier := {z | ∀ i, z i ∈ W.slot h n i}
  zero_mem' := fun _ => AddSubgroup.zero_mem _
  add_mem' := fun a b i => AddSubgroup.add_mem _ (a i) (b i)
  neg_mem' := fun a i => AddSubgroup.neg_mem _ (a i)

lemma entry {v : I →₀ M} (e : v ∈ W.totalGrade h n) (i : I) (u : i ∈ v.support) :
    h i ≤ n ∧ v i ∈ W.grade (n-h i) := by
  have t : v i ∈ W.slot h n i := e i
  rw [slot] at t
  split at t
  · exact ⟨by assumption,t⟩
  · exact False.elim (mem_support_iff.mp u (AddSubgroup.mem_bot.mp t))

lemma single_grade {i : I} {z : M} (e : h i + k = n) (a : z ∈ W.grade k) :
    single i z ∈ W.totalGrade h n := by
  intro j
  by_cases w : i=j
  · subst j;rw [single_eq_same,slot,ite_eq_left (by omega),show n-h i=k by omega];exact a
  · rw [single_eq_of_ne (Ne.symm w)];exact AddSubgroup.zero_mem _

end Left
end FiniteOrderTools.Paths
