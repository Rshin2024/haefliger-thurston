import TransportCore.PathsScan

/-! The simplicial composition formula for an old face and any
ordered list over it. -/

noncomputable section
namespace FiniteOrderTools.Paths.Alphabet
open Wall Refinement Finsupp
open scoped Classical

variable {I J K M A : Type} [AddCommGroup M] [Ring A]
  {D : DGA A} {L : Shape D} {h : I → ℕ} {π : J → I} {ts : List I}
  {ys : List J} {p : Key I K} {i : I} {keep : I → Prop}
  (E : Alphabet L K) (W : Left L M)

lemma pick_cons (e : ∀ v ∈ ts, id v ≠ i) (b : A) (u : Chain I K M) :
    E.pick W id keep (i::ts) (E.prepend i b u) = E.via id keep i ts b u := by
  erw [E.pick_eq W id keep i,E.via_hit_prepend id keep i i,E.first_prepend,post_unit,
    E.via_skip id keep e,mul_one]

theorem pick_composition (s : Strict h (vertices p)) (r : Safe keep (vertices p))
    (t : ts.Sublist (vertices p)) (d : keep (last p)) (w : Align h π ts ys) (z : M) :
    E.pick W π (keep ∘ π) ys (E.pick W id keep ts (single p z)) =
      E.pick W π (keep ∘ π) ys (single p z) := by
  obtain ⟨i,l⟩ := p
  induction l generalizing i z ts with
  | nil =>
    change ts.Sublist [i] at t
    cases t with
    | cons _ h0 =>
      obtain rfl := List.sublist_nil.mp h0
      cases ys with
      | cons _ _ => exact False.elim (List.not_mem_nil w.head)
      | nil => rw [E.pick_nil,E.pick_nil]
    | cons_cons _ h0 =>
      obtain rfl := List.sublist_nil.mp h0
      erw [E.pick_identity W s d]
  | cons u l ih =>
    obtain ⟨k,x⟩ := u
    let q : Key I K := (x,l)
    change Strict h (i::vertices q) at s
    change Safe keep (i::vertices q) at r
    change ts.Sublist (i::vertices q) at t
    change keep (last (step i k q)) at d
    rw [last_step] at d
    change E.pick W π _ ys (E.pick W id keep ts (single (step i k q) z)) =
      E.pick W π _ ys (single (step i k q) z)
    rw [← E.prepend_single]
    cases t with
    | cons _ t =>
      have v := s.missing t
      have m : ∀ y ∈ ys, π y ≠ i := fun y hy => v _ (w.inside _ hy)
      rw [E.pick_skip W id keep v,E.pick_skip W π _ m,post_single]
      exact ih w _ _ s.tail r.tail t d
    | cons_cons _ t =>
      rw [E.pick_cons W (s.missing t)]
      cases ys with
      | nil => rw [E.pick_nil,E.pick_nil]
      | cons y ys =>
        rw [E.pick_eq W π _ y,E.pick_eq W π _ y,
          E.via_rescan s r t d w (by simp)]

lemma lengthSign_single (p : Key I K) (z : M) :
    E.lengthSign I M (single p z) = sign _ p.2.length (single p z) := by
  obtain ⟨i,l⟩ := p
  induction l generalizing i with
  | nil => exact E.lengthSign_root _ _
  | cons u l ih =>
    obtain ⟨k,j⟩ := u
    change E.lengthSign I M (single (step i k (j,l)) z) =
      sign _ (l.length+1) (single (step i k (j,l)) z)
    rw [← E.prepend_single,E.lengthSign_prepend,ih,sign_natural,sign_succ]

lemma lengthSign_line {u : Chain I K M} (e : u ∈ line K M ts) :
    E.lengthSign I M u = sign _ (ts.length-1) u := by
  apply each_eq
  intro p hp
  rw [E.lengthSign_single,← e p hp,vertices,List.length_cons,List.length_map,Nat.succ_sub_one]

lemma twist_single (p : Key I K) (z : M) :
    E.twist I M (single p z) ∈ line K M (vertices p) := by
  obtain ⟨i,l⟩ := p
  induction l generalizing i with
  | nil => exact (E.twist_root i z).symm ▸ root_line K i z
  | cons u l ih =>
    obtain ⟨k,j⟩ := u
    change E.twist I M (single (step i k (j,l)) z) ∈ line K M (i::vertices (j,l))
    rw [← E.prepend_single,E.twist_prepend]
    exact E.prepend_line _ _ (ih _)

lemma arrows_single (p : Key I K) (z : M) :
    E.arrows I M (single p z) ∈ line K M (vertices p) := by
  obtain ⟨i,l⟩ := p
  induction l generalizing i with
  | nil =>
    change E.arrows I M (root K i z) ∈ _
    rw [E.arrows_root];exact AddSubgroup.zero_mem _
  | cons u l ih =>
    obtain ⟨k,j⟩ := u
    change E.arrows I M (single (step i k (j,l)) z) ∈ line K M (i::vertices (j,l))
    rw [← E.prepend_single,E.arrows_prepend]
    exact AddSubgroup.add_mem _ (E.prepend_line _ _ (E.twist_single _ _)) (E.prepend_line _ _ (ih _))

lemma tensor_single (p : Key I K) (z : M) :
    E.tensor W I (single p z) ∈ line K M (vertices p) := by
  rw [E.tensor_eq,post_single]
  exact AddSubgroup.add_mem _ (E.arrows_single _ _) (E.twist_single _ _)

lemma tensor_line {u : Chain I K M} (e : u ∈ line K M ts) : E.tensor W I u ∈ line K M ts := by
  apply each_mem
  intro p hp
  rw [← e p hp]
  exact E.tensor_single _ _ _

end FiniteOrderTools.Paths.Alphabet
