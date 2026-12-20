import BridgeColor

/-! Restricting a signed list to its surviving terms preserves the
degree and the height filtration. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor
variable {G I J V : Type} [AddCommGroup V] {n m k r : ℕ}
open scoped Classical

variable {x y : Col I G} {t : Pin I G}


def full (P : Pin I G → Prop) : AddSubgroup (Col I G) where
  carrier := {x | ∀ t ∈ (pack x).support, P t}
  zero_mem' := by change ∀ t ∈ (pack (0 : Col I G)).support, P t; simp
  add_mem' := fun {x y} hx hy t p => (Finset.mem_union.mp (pin_union x y p)).elim (hx t) (hy t)
  neg_mem' := by
    intro x h t p
    rw [map_neg,support_neg] at p
    exact h t p

lemma full_single {P : Pin I G → Prop} {i : I} {l : List G}
    (a : ∀ h : Clear l, P (i,⟨l,h⟩)) : single i (simplex l) ∈ full P := by
  intro t ht
  obtain ⟨g,r⟩ := pin_single ht
  rcases t with ⟨j,⟨v,w⟩⟩
  change j=i at g
  change v=l at r
  subst j;subst v
  exact a w

lemma full_mem {P : Pin I G → Prop} (a : x ∈ full P) (e : t ∈ (pack x).support) :
    P t := a _ e

variable [Monoid G] {h : I → ℕ}

lemma full_grade (a : x ∈ graded (shape G) h n) :
    x ∈ full (fun t => h t.1+t.2.val.length = n+1) := by
  change (AddMonoidHom.id _) x ∈ _
  apply column_mem
  intro i hi
  obtain ⟨e,g⟩ := degree_entry a i hi
  change singleAddHom i (x i) ∈ full (fun t => h t.1+t.2.val.length = n+1)
  change x i ∈ level G (n-h i) at g
  apply map_of_span _ g
  rintro _ ⟨l,t,_,rfl⟩
  apply full_single
  intro a
  dsimp only
  omega

lemma pin_grade (a : x ∈ graded (shape G) h n) (e : t ∈ (pack x).support) :
    atomOf t ∈ graded (shape G) h n := by
  have d := full_mem (full_grade a) e
  have u := List.length_pos_iff.mpr t.2.property.1
  have q : t.2.val.length = (t.2.val.length-1)+1 := by omega
  exact single_degree _ _ (by omega) (simplex_grade q)

lemma pin_low (a : x ∈ low (Normal G) h n) (e : t ∈ (pack x).support) :
    atomOf t ∈ low (Normal G) h n := by
  have q : x ∈ full (fun t => h t.1<n) := by
    change (AddMonoidHom.id _) x ∈ _
    apply column_mem
    intro i hi
    have d := low_iff.mp a i hi
    change single i (x i) ∈ _
    generalize x i = z
    induction z using normal_induction with
    | zero => simp
    | neg _ ih => rw [single_neg]; exact AddSubgroup.neg_mem _ ih
    | add _ _ ih ik => rw [single_add]; exact AddSubgroup.add_mem _ ih ik
    | init y ys => exact full_single (fun _ => d)
  exact single_low _ (full_mem q e)

end HaefligerThurston.Wall.Tuples.Bridge
