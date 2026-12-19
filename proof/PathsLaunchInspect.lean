import PathsLaunchResult

/-!
# Reading the simultaneous position bound on actual horizontal slots

Flatten a row without forgetting either the position tuple or the
horizontal key. Each occupied slot still has a signed expression by
the prescribed vertical symbols. One retained position controls its
entire cost.
-/

noncomputable section
namespace HaefligerThurston.Paths.Pos
open Refinement Refinement.Tuples
open Finsupp (single singleAddHom)
open scoped Classical

variable {I X M : Type} [AddCommGroup M] {r n b : ℕ}

def flatten (X I M : Type) [AddCommGroup M] : Row X (I →₀ M) →+ (List X × I) →₀ M where
  toFun x := x.uncurry
  map_zero' := by apply Finsupp.ext;intro;rfl
  map_add' := by intros;apply Finsupp.ext;intro;rfl

def hit {X : Type} : Option X → List X → Prop
  | none,_ => True
  | some x,l => x∈l

def inspect (I M : Type) [AddCommGroup M] (t : Option X) :=
  (Finsupp.filterAddHom (M:=M) (fun q : List X × I => hit t q.1)).comp (flatten X I M)

lemma inspect_val (t : Option X) (u : Row X (I →₀ M)) (l : List X) (i : I) :
    inspect I M t u (l,i) = if hit t l then u l i else 0 := by
  rw [inspect,AddMonoidHom.comp_apply]
  exact Finsupp.filter_apply _ _ _

lemma inspect_one (t : Option X) (l : List X) (i : I) (z : M) :
    inspect I M t (single l (single i z)) = if hit t l then single (l,i) z else 0 := by
  rw [inspect,AddMonoidHom.comp_apply]
  change Finsupp.filter _ (Finsupp.uncurry (single l (single i z))) = _
  rw [Finsupp.uncurry_single]
  split
  · rename_i h;exact Finsupp.filter_single_of_pos (fun q : List X × I => hit t q.1) h
  rename_i h;exact Finsupp.filter_single_of_neg (fun q : List X × I => hit t q.1) h

variable {T : List X × (I →₀ M) → Prop} {P : List X × I → M → Prop}
  {u : Row X (I →₀ M)} {v : I →₀ M} {a : Budget X}

lemma inspect_price (e : Paid gen T (fun p => charge p.1) a u)
    (h : ∀ q, T q → ∃ i z, P (q.1,i) z ∧ single i z=q.2) (t : Option X) :
    Terms (named P) (a t) (inspect I M t u) := by
  induction e with
  | zero => rw [map_zero];exact Terms.empty
  | neg _ ih => rw [map_neg];exact ih.neg
  | add _ _ ih ik => rw [map_add];exact ih.add ik
  | raise _ b ih => exact ih.enlarge (b _)
  | @one q a =>
    obtain ⟨i,z,hz,eq⟩ := h q a
    rw [gen,←eq,inspect_one]
    split
    · rename_i k
      have w : charge q.1 t = 1 := by
        cases t with
        | none => rfl
        | some t => rw [charge,ticket_fee,ite_eq_left (show t∈q.1 from k)]
      rw [w];exact Terms.single ⟨_,_,hz,rfl⟩
    exact Terms.empty

lemma named_entry {Q : I → M → Prop} (e : Terms (named Q) n v) (i : I) :
    Terms (Q i) n (v i) := by
  rw [← mul_one n]
  apply e.map (Finsupp.applyAddHom i)
  rintro _ ⟨j,z,h,rfl⟩
  change Terms _ _ (single j z i)
  by_cases a : i=j
  · subst j;rw [Finsupp.single_eq_same];exact Terms.single h
  rw [Finsupp.single_eq_of_ne a];exact Terms.empty

lemma named_count {Q : I → M → Prop} (e : Terms (named Q) n v) : v.support.card ≤ n := by
  induction e with
  | zero => simp
  | single h =>
    obtain ⟨i,z,_,rfl⟩ := h
    exact (Finset.card_le_card Finsupp.support_single_subset).trans (by simp)
  | neg _ ih => rwa [Finsupp.support_neg]
  | add _ _ a b =>
    exact (Finset.card_le_card Finsupp.support_add).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add a b))
  | enlarge _ h ih => exact ih.trans h

lemma exists_term {P : M → Prop} {z : M} (e : Terms P n z) (h : z≠0) : ∃ a, P a := by
  by_contra t
  exact h (AddSubgroup.mem_bot.mp (e.mem _ (fun v k => (t ⟨v,k⟩).elim)))

lemma inspect_count (e : Paid gen T (fun p => charge p.1) a u)
    (h : ∀ q, T q → ∃ i z, P (q.1,i) z ∧ single i z=q.2) (t : Option X) :
    (u.uncurry.support.filter fun q => hit t q.1).card ≤ a t := by
  have b := named_count (inspect_price e h t)
  rw [inspect,AddMonoidHom.comp_apply] at b
  change (Finsupp.filter _ u.uncurry).support.card ≤ _ at b
  rw [Finsupp.support_filter] at b
  exact b

lemma inspect_entry (e : Paid gen T (fun p => charge p.1) a u)
    (h : ∀ q, T q → ∃ i z, P (q.1,i) z ∧ single i z=q.2)
    {l : List X} (i : I) {p : X} (hl : p∈l) :
    Terms (P (l,i)) (a (some p)) (u l i) := by
  have b := named_entry (inspect_price e h (some p)) (l,i)
  rwa [inspect_val,ite_eq_left (show hit (some p) l from hl)] at b

end HaefligerThurston.Paths.Pos
