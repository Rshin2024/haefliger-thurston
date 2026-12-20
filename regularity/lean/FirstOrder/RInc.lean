import FirstOrder.RData
import Mathlib.Data.List.Sublists

/-! A position can be used only in its stage window. The signed occurrence
budget bounds how many lists in one stage contain the position. Passing to
nonempty sublists and the possible time faces costs a uniform finite factor. -/
noncomputable section
namespace HTFirst.R
open FiniteOrderTools
open scoped Classical

private theorem paid_hit_count {A : Type} [AddCommGroup A]
    {ok : List Addr × A → Prop} {bill : Paths.Budget Addr}
    {u : Paths.Pos.Row Addr A} (x : Addr)
    (h : Paths.Paid Paths.Pos.gen ok (fun p => Paths.charge p.1) bill u) :
    (u.support.filter fun l => x ∈ l).card ≤ bill (some x) := by
  induction h with
  | zero => simp
  | @one p _ =>
    have hs : (Paths.Pos.gen p).support ⊆ {p.1} := Finsupp.support_single_subset
    refine (Finset.card_le_card (Finset.filter_subset_filter (fun l => x ∈ l) hs)).trans ?_
    by_cases hx : x ∈ p.1
    · rw [Paths.charge, Paths.ticket_fee, ite_eq_left hx]
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_singleton _)
    · simp [Paths.charge, Paths.ticket, hx]
  | neg _ ih => rwa [Finsupp.support_neg]
  | @add r s a b _ _ iha ihb =>
    have hs : (a + b).support ⊆ a.support ∪ b.support := Finsupp.support_add
    have sub := Finset.filter_subset_filter (fun l => x ∈ l) hs
    rw [Finset.filter_union] at sub
    exact (Finset.card_le_card sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add iha ihb))
  | raise _ le ih => exact ih.trans (le _)

private theorem union_bound {α β : Type} [DecidableEq β] {s : Finset α}
    {f : α → Finset β} {M N : ℕ} (hs : s.card ≤ M)
    (hf : ∀ a ∈ s, (f a).card ≤ N) : (s.biUnion f).card ≤ M * N := by
  calc
    _ ≤ ∑ a ∈ s, (f a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ s, N := Finset.sum_le_sum hf
    _ = s.card * N := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hs

private def tags (i : ℕ) (l : List Addr) : Finset Key :=
  [⟨i,l,false⟩, ⟨i,l,true⟩, ⟨i+1,l,false⟩].toFinset

private def descendants (i : ℕ) (l : List Addr) : Finset Key :=
  l.sublists.toFinset.biUnion (tags i)

private theorem descendants_card (i : ℕ) {l : List Addr} {d : ℕ}
    (hl : l.length ≤ d+1) : (descendants i l).card ≤ 2^(d+1) * 3 := by
  have h : l.sublists.toFinset.card ≤ 2^(d+1) := by
    refine (List.toFinset_card_le _).trans ?_
    rw [List.length_sublists]
    exact Nat.pow_le_pow_right (by decide) hl
  exact union_bound h (fun m _ => List.toFinset_card_le
    ([⟨i,m,false⟩, ⟨i,m,true⟩, ⟨i+1,m,false⟩] : List Key))

private theorem mem_descendants {a b : Key} (h : a.under b) :
    b ∈ descendants a.i a.l := by
  refine Finset.mem_biUnion.mpr ⟨b.l, List.mem_toFinset.mpr
    (List.mem_sublists.mpr h.2.1), ?_⟩
  rcases b with ⟨i,l,t⟩
  have hi : (a.i = i ∧ a.h = t) ∨
      (a.h = true ∧ t = false ∧ (i = a.i ∨ i = a.i + 1)) := h.2.2
  rcases hi with ⟨rfl, _⟩ | ⟨_, rfl, rfl | rfl⟩
  · cases t <;> simp [tags]
  · simp [tags]
  · simp [tags]

variable {G : Type} [AddCommGroup G] {S : Paths.Pos.Stage (ℕ →₀ G × G)}
    {y : Fam G} {d R D : ℕ} {M : ℕ → ℕ}

theorem live_length (hy : S.Mixed d R D M y) {a : Key} (ha : Live y a) :
    a.l.length ≤ d+1 := by
  obtain ⟨b,hb,h⟩ := ha
  exact h.2.1.length_le.trans (hy.support b.i b.l (Finsupp.mem_support_iff.mpr hb)).2.1

theorem incidence_bound (hy : S.Mixed d R D M y) :
    Assembly.Incidence (fun a : Key => fun x : Addr => x ∈ a.l) {a | Live y a}
      ((2*R+1) * (D * (2^(d+1) * 3))) := by
  intro x
  let hits (i : ℕ) := (y i).support.filter fun l => x ∈ l
  let stage (i : ℕ) := (hits i).biUnion (descendants i)
  refine ⟨(Paths.Pos.window R x.1).biUnion stage, ?_, ?_⟩
  · apply union_bound (Paths.Pos.window_size R x.1)
    intro i _
    have hi : (hits i).card ≤ D := paid_hit_count x (hy i)
    apply union_bound hi
    intro l hl
    exact descendants_card i (hy.support i l (Finset.mem_filter.mp hl).1).2.1
  · intro a ha hx
    obtain ⟨b,hb,h⟩ := ha
    have hs := Finsupp.mem_support_iff.mpr hb
    have hm : x ∈ b.l := h.2.1.subset hx
    have hw := Paths.Pos.in_window.mpr ((hy.support b.i b.l hs).2.2 x hm).1.symm
    exact Finset.mem_biUnion.mpr ⟨b.i, hw, Finset.mem_biUnion.mpr
      ⟨b.l, Finset.mem_filter.mpr ⟨hs, hm⟩, mem_descendants h⟩⟩

theorem incidence (hy : S.Mixed d R D M y) :
    Assembly.Bounded (fun a : Key => fun x : Addr => x ∈ a.l) {a | Live y a} :=
  ⟨_, incidence_bound hy⟩

end HTFirst.R
