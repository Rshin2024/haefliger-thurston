import FiniteDirect.AffinePlotOrderedPrism
import FiniteDirect.AffinePlotCount
import TransportCore.PlaceComplexVector
import Mathlib.Data.List.Chain

/-!
# Clocks on an ordered staircase

Each edge of an ordered shuffle advances exactly one of its two factors.
After processing several marks, at most one processed clock changes on
any edge. Thus more processed marks than edges force a constant clock.
-/

namespace HTRange
open FiniteOrderTools FiniteOrderTools.AffinePlot.Stairs
open FiniteOrderTools.Refinement FiniteOrderTools.Refinement.Tuples
open FiniteOrderTools.Placement.Linear

variable {m l : ℕ} {B : Type}

private lemma built_mem {X : Type} {P : List X → Prop} {k : ℕ} {z : Raw X}
    (h : Built word P k z) : z ∈ words P := by
  induction h with
  | zero => exact AddSubgroup.zero_mem _
  | atom h => exact word_mem h
  | neg _ ih => exact AddSubgroup.neg_mem _ ih
  | add _ _ ih ik => exact AddSubgroup.add_mem _ ih ik
  | le _ _ ih => exact ih

/-- The diagonal shuffle on the ordered vertices uses only staircase words. -/
theorem divide_ordered (m : ℕ) :
    divide _ (ordered m) ∈ words (StairPath (List.ofFn (id : Fin (m+1) → _))) := by
  rw [ordered, List.ofFn_succ, divide_cons]
  exact built_mem (staircase_count _ _)

/-- Test an evaluation on the words of the right length in the staircase. -/
theorem divide_span {A : Type} [AddCommGroup A] {T : AddSubgroup A} {m : ℕ}
    (F : Labelled (Fin (m+1) × Fin (m+1)) A)
    (h : ∀ v, StairPath (List.ofFn (id : Fin (m+1) → _)) (List.ofFn v) → F m v ∈ T) :
    draw F (divide _ (ordered m)) ∈ T := by
  apply map_words _ (divide_ordered m)
  intro u hu
  obtain ⟨v,rfl⟩ := vector_of_length u (hu.length.trans List.length_ofFn)
  rw [Placement.Linear.draw_vector]
  exact h v hu

private theorem edges_ofFn {X : Type} {R : X → X → Prop} {v : Fin (m+1) → X} :
    (List.ofFn v).IsChain R ↔ ∀ x : Fin m, R (v x.castSucc) (v x.succ) := by
  simp_rw [List.isChain_iff_getElem, List.getElem_ofFn, List.length_ofFn]
  constructor
  · intro h x
    exact h x.val (Nat.succ_lt_succ x.isLt)
  · intro h j hj
    exact h ⟨j,Nat.lt_of_succ_lt_succ hj⟩

private def advance (a b : Fin (m+1)) : Prop :=
  ∃ j : Fin m, a = j.castSucc ∧ b = j.succ

private def unitStep (a b : Fin (m+1) × Fin (m+1)) : Prop :=
  (advance a.1 b.1 ∧ a.2 = b.2) ∨ (a.1 = b.1 ∧ advance a.2 b.2)

private lemma path_step {xs ys : List (Fin (m+1))} {us}
    (h : Tuples.Path xs ys us) (a : xs.IsChain advance) (b : ys.IsChain advance) :
    us.IsChain unitStep := by
  induction h with
  | last => exact .singleton _
  | @first x y xs ys us h ih =>
    cases xs with
    | nil => cases h
    | cons z zs =>
      obtain ⟨v,rfl⟩ := h.start
      obtain ⟨ha,hb⟩ := List.isChain_cons_cons.mp a
      exact List.isChain_cons_cons.mpr ⟨Or.inl ⟨ha,rfl⟩, ih hb b⟩
  | @second x y xs ys us h ih =>
    cases ys with
    | nil => cases h
    | cons z zs =>
      obtain ⟨v,rfl⟩ := h.start
      obtain ⟨ha,hb⟩ := List.isChain_cons_cons.mp b
      exact List.isChain_cons_cons.mpr ⟨Or.inr ⟨rfl,ha⟩, ih a hb⟩

/-- One factor traverses a consecutive original edge and the other stays put. -/
theorem stair_step {v : Fin (m+1) → Fin (m+1) × Fin (m+1)}
    (h : StairPath (List.ofFn (id : Fin (m+1) → _)) (List.ofFn v)) (x : Fin m) :
    ((∃ j : Fin m, (v x.castSucc).1 = j.castSucc ∧ (v x.succ).1 = j.succ) ∧
      (v x.castSucc).2 = (v x.succ).2) ∨
    ((v x.castSucc).1 = (v x.succ).1 ∧
      ∃ j : Fin m, (v x.castSucc).2 = j.castSucc ∧ (v x.succ).2 = j.succ) := by
  have e : (List.ofFn (id : Fin (m+1) → _)).IsChain advance :=
    edges_ofFn.mpr fun i => ⟨i,rfl,rfl⟩
  obtain ⟨u,a,b,he,hp⟩ := h
  rw [he] at e
  obtain ⟨ha,hb⟩ := List.isChain_split.mp e
  exact edges_ofFn.mp (path_step hp ha hb) x

/-- At most one processed clock changes between consecutive vertices. -/
def OneClock (S : Finset B) (b : B → Fin (m+1) → Fin (l+1)) : Prop :=
  ∀ x : Fin m, ∀ i ∈ S, ∀ j ∈ S,
    b i x.castSucc ≠ b i x.succ → b j x.castSucc ≠ b j x.succ → i = j

theorem OneClock.empty (b : B → Fin (m+1) → Fin (l+1)) : OneClock ∅ b := by
  intro _ i hi
  exact (Finset.notMem_empty i hi).elim

theorem OneClock.step [DecidableEq B] {S : Finset B} {b : B → Fin (m+1) → Fin (l+1)}
    (h : OneClock S b) (j : B) {v : Fin (m+1) → Fin (m+1) × Fin (m+1)}
    (hv : StairPath (List.ofFn (id : Fin (m+1) → _)) (List.ofFn v)) :
    OneClock (insert j S) (fun i x => b i (if i = j then (v x).1 else (v x).2)) := by
  intro x a ha c hc ha' hc'
  rcases stair_step hv x with ⟨_,hr⟩ | ⟨hl,t,h₁,h₂⟩
  · have only_j (i : B) (hi :
        b i (if i = j then (v x.castSucc).1 else (v x.castSucc).2) ≠
        b i (if i = j then (v x.succ).1 else (v x.succ).2)) : i = j := by
      by_contra hn
      exact hi (by rw [ite_eq_right hn, ite_eq_right hn, hr])
    exact (only_j a ha').trans (only_j c hc').symm
  · have old (i : B) (hi : i ∈ insert j S) (he :
        b i (if i = j then (v x.castSucc).1 else (v x.castSucc).2) ≠
        b i (if i = j then (v x.succ).1 else (v x.succ).2)) :
        i ∈ S ∧ b i t.castSucc ≠ b i t.succ := by
      have hn : i ≠ j := fun hij => he (by rw [ite_eq_left hij, ite_eq_left hij, hl])
      rw [ite_eq_right hn, ite_eq_right hn, h₁, h₂] at he
      exact ⟨(Finset.mem_insert.mp hi).resolve_left hn, he⟩
    obtain ⟨haS,ea⟩ := old a ha ha'
    obtain ⟨hcS,ec⟩ := old c hc hc'
    exact h t a haS c hcS ea ec

theorem OneClock.constant {S : Finset B} {b : B → Fin (m+1) → Fin (l+1)}
    (h : OneClock S b) (hc : m < S.card) :
    ∃ i ∈ S, ∃ c, b i = fun _ => c := by
  classical
  by_contra hbad
  have change_at (i : S) : ∃ x : Fin m, b i x.castSucc ≠ b i x.succ := by
    by_contra! he
    apply hbad
    refine ⟨i, i.property, b i 0, ?_⟩
    funext j
    induction j using Fin.induction with
    | zero => rfl
    | succ t ih => exact (he t).symm.trans ih
  choose f hf using change_at
  have hinj : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    apply h (f i) i i.property j j.property (hf i)
    rw [he]
    exact hf j
  have hle := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe, Fintype.card_fin] at hle
  exact (Nat.not_le_of_lt hc) hle

end HTRange
