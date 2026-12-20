import GridOperation

/-! A rule can be specified one arity at a time. In particular,
the decision which new collar to use is made once on the standard simplex. -/
noncomputable section
namespace HaefligerThurston.Diagram.Grid
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open HaefligerThurston.AffinePlot.Stairs
variable {X Y V Ω : Type} {n m k : ℕ}
variable {B : Type}
open scoped Classical

def arity (u : ∀ n, Raw (Parameter Ω (Fin n))) (X : Type) :
    Raw X →+ Raw (Parameter Ω X) :=
  FreeAbelianGroup.lift fun l => reindex (change Ω l.get) (u l.length)

lemma arity_word (u : ∀ n, Raw (Parameter Ω (Fin n))) (l : List X) :
    arity u X (word l) = reindex (change Ω l.get) (u l.length) :=
  FreeAbelianGroup.lift_apply_of _ _

lemma arity_vector (u : ∀ n, Raw (Parameter Ω (Fin n))) (v : Fin n → X) :
    arity u X (word (List.ofFn v)) = reindex (change Ω v) (u n) := by
  rw [arity_word]
  generalize e : List.ofFn v = l
  have t : l.length = n := e ▸ List.length_ofFn
  subst n
  have h : v = l.get := by
    apply List.ofFn_injective
    rw [e,List.ofFn_get]
  rw [h]

lemma arity_natural (u : ∀ n, Raw (Parameter Ω (Fin n))) (f : X → Y) (z : Raw X) :
    reindex (change Ω f) (arity u X z) = arity u Y (reindex f z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | of l =>
    change reindex _ (arity u X (word l)) = arity u Y (reindex f (word l))
    rw [arity_word,reindex_comp,reindex_word]
    conv_rhs => rw [←List.ofFn_get l,List.map_ofFn,arity_vector]
    rfl

def part (p : X → B) (i : B) : FreeAbelianGroup X →+ FreeAbelianGroup X :=
  FreeAbelianGroup.lift (fun x => if p x=i then FreeAbelianGroup.of x else 0)

lemma part_of (p : X → B) (i : B) (x : X) :
    part p i (FreeAbelianGroup.of x) = if p x=i then FreeAbelianGroup.of x else 0 :=
  FreeAbelianGroup.lift_apply_of _ _

lemma part_sum [Fintype B] (p : X → B) (x : FreeAbelianGroup X) :
    ∑ i, part p i x = x := by
  induction x using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,Finset.sum_neg_distrib,ih]
  | add _ _ ih ik => simp only [map_add,Finset.sum_add_distrib,ih,ik]
  | of x => simp [part_of]

lemma part_built {P : X → Prop} {z : FreeAbelianGroup X} (p : X → B) (i : B)
    (h : Built FreeAbelianGroup.of P n z) :
    Built FreeAbelianGroup.of (fun x => P x ∧ p x=i) n (part p i z) := by
  apply h.map
  intro x hx
  rw [part_of]
  split
  · exact .atom ⟨hx,by assumption⟩
  · exact .le .zero (Nat.zero_le _)

end HaefligerThurston.Diagram.Grid
