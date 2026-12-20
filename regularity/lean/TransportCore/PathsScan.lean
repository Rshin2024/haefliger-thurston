import TransportCore.PathsPickLine

/-!
# A second selection on a compressed path

Keeping any ordered sublist of the old vertices before making the
final selection gives the same answer whenever the latter is
supported on that sublist. This statement includes projections to an
invisible terminal and all repeated vertices.
-/

noncomputable section
namespace FiniteOrderTools.Paths.Alphabet
open Wall Refinement Finsupp
open scoped Classical

variable {I J K M A : Type} [AddCommGroup M] [Ring A]
  {D : DGA A} {L : Shape D} {h : I → ℕ} {π : J → I} {xs ts : List I}
  {ys : List J} {p : Key I K} {i : I} {j : J} {keep : I → Prop}
  (E : Alphabet L K)

lemma scan_initial {u v : Chain I K M}
    (hu : u ∈ line K M (i::ts)) (hv : v ∈ line K M (i::xs))
    (s : Strict h (i::ts))
    (miss : ∀ {ys}, Align h π ts ys → (∀ y ∈ ys, π y ≠ i) →
      ∀ {j}, (ys = [] → keep (π j) → keep i) → ∀ a,
        E.via π (keep ∘ π) j ys a u = E.via π (keep ∘ π) j ys a v)
    (w : Align h π (i::ts) ys) (e : ys = [] → keep (π j) → keep i) (a : A) :
    E.via π (keep ∘ π) j ys a u = E.via π (keep ∘ π) j ys a v := by
  induction ys generalizing j a with
  | nil => exact miss (.nil _ _ _) (by simp) e a
  | cons y ys ih =>
    by_cases b : π y = i
    · subst i
      rw [E.via_hit_line π _ _ _ _ hu,E.via_hit_line π _ _ _ _ hv,ih w.tail (fun _ => id)]
    have d := w.none s b
    exact miss (w.drop d) d e _

lemma via_nil_gate {a : A} {z : M} (e : keep (π j) → keep i) :
    E.via π (keep ∘ π) j [] a (gate K keep i z) =
      D.e a • gate K (keep ∘ π) j z := by
  by_cases t : keep i
  · rw [gate,ite_eq_left t,E.via_nil_root]
  have n : ¬ keep (π j) := mt e t
  simp [gate,t,n]

lemma via_rescan (s : Strict h (i::vertices p)) (r : Safe keep (i::vertices p))
    (t : ts.Sublist (vertices p)) (d : keep (last p))
    (w : Align h π (i::ts) ys) (e : ys = [] → keep (π j) → keep i) (a b : A) (z : M) :
    E.via π (keep ∘ π) j ys a (E.via id keep i ts b (single p z)) =
      E.via π (keep ∘ π) j ys a (E.prepend i b (single p z)) := by
  obtain ⟨o,l⟩ := p
  induction l generalizing o i j ts ys a b with
  | nil =>
    change Strict h (i::[o]) at s
    refine E.scan_initial (E.via_line keep s.tail (.ident s.tail t) i b z)
      (E.prepend_line _ _ (line_single _ _)) (s.sublist (t.cons_cons _)) ?_ w e a
    intro us reach skip k hk c
    change ts.Sublist [o] at t
    cases t with
    | cons _ h0 =>
      obtain rfl := List.sublist_nil.mp h0
      cases us with
      | cons _ _ =>  exact False.elim (List.not_mem_nil reach.head)
      | nil =>
        change E.via π _ k [] c (E.via id keep i [] b (root K o z)) =
          E.via π _ k [] c (E.prepend i b (root K o z))
        rw [E.via_nil_root,map_zsmul,E.via_nil_gate (hk rfl),E.via_nil_prepend,E.via_nil_root,
          map_mul,mul_smul]
    | cons_cons _ h0 =>
      obtain rfl := List.sublist_nil.mp h0
      change keep o at d
      change E.via π _ k us c (E.via id keep i [id o] b (root K (id o) z)) =
        E.via π _ k us c (E.prepend i b (root K o z))
      erw [E.via_hit_root id keep i o,E.via_nil_root,map_one D.e,one_smul]
      simp [gate,d]
  | cons u l ih =>
    obtain ⟨k,x⟩ := u
    let q : Key I K := (x,l)
    change Strict h (i::o::vertices q) at s
    change Safe keep (i::o::vertices q) at r
    change ts.Sublist (o::vertices q) at t
    change keep (last (step o k q)) at d
    rw [last_step] at d
    change E.via π _ j ys a (E.via id keep i ts b (single (step o k q) z)) =
      E.via π _ j ys a (E.prepend i b (single (step o k q) z))
    refine E.scan_initial (E.via_line keep (p:=step o k q) s.tail (.ident s.tail t) i b z)
      (E.prepend_line _ _ (line_single _ _)) (s.sublist (t.cons_cons _)) ?_ w e a
    intro us reach skip m hm c
    rw [← E.prepend_single,E.via_skip π _ skip]
    cases t with
    | cons _ t =>
      have xmiss := s.tail.missing t
      have zmiss : ∀ y ∈ us, π y ≠ o := fun y hy => xmiss _ (reach.inside y hy)
      have sub : (i::vertices q).Sublist (i::o::vertices q) :=
        ((List.Sublist.refl _).cons o).cons_cons i
      rw [E.via_skip id keep xmiss,E.via_skip π _ zmiss,← mul_assoc]
      have a := ih (reach.widen (List.sublist_cons_self _ _)) hm c (E.atom k*b) x
        (s.sublist sub) (r.sublist sub) t d
      rw [E.via_skip π _ skip] at a
      exact a
    | cons_cons _ t =>
      have xmiss := s.tail.missing t
      have hm' : us = [] → keep (π m) → keep o := fun w h => r.next _ (by simp) (hm w h)
      erw [E.via_hit_prepend id keep i o,E.via_skip id keep xmiss,mul_one,E.via_skip π _ skip]
      exact ih reach hm' _ _ x s.tail r.tail t d

end FiniteOrderTools.Paths.Alphabet
