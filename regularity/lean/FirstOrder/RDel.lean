import FirstOrder.RKey
import TransportCore.AssemblyWidth

/-! The unaugmented positional differential, with support and coefficient bounds. -/

noncomputable section
namespace HTFirst.R

open FiniteOrderTools FiniteOrderTools.Paths
open Refinement.Tuples Finsupp
open scoped Classical

@[simp] theorem del_nil (l : List Addr) : del l [] = 0 := by
  exact Finsupp.erase_same

theorem attach_del {A : Type} [AddCommGroup A] (x : A)
    (l : List Addr) {m : List Addr} (hm : m ≠ []) :
    Pos.attach x (faces l) m = del l m • x := by
  have e := Pos.vertical_eval (zmultiplesHom A x) (Pos.attach (1 : ℤ) (faces l)) m
  rw [Pos.vertical_attach, zmultiplesHom_apply, one_zsmul, zmultiplesHom_apply] at e
  rw [del, Finsupp.erase_ne hm]
  exact e

private theorem attach_control {P : List Addr → Prop} {n : ℕ} {v : Raw Addr}
    (w : Assembly.Prism.ListBound P n v) (m : List Addr) :
    ((Pos.attach (1 : ℤ) v m).natAbs ≤ n) ∧ (Pos.attach (1 : ℤ) v m ≠ 0 → P m) := by
  induction w with
  | empty => simp
  | @one l h =>
    rw [Pos.attach_word]
    by_cases e : m = l
    · subst m
      exact ⟨by simp, fun _ => h⟩
    · simp [Finsupp.single_eq_of_ne e]
  | neg _ ih =>
    rw [map_neg, Finsupp.neg_apply, Int.natAbs_neg]
    exact ⟨ih.1, fun h => ih.2 (neg_ne_zero.mp h)⟩
  | add _ _ ih ik =>
    rw [map_add, Finsupp.add_apply]
    refine ⟨(Int.natAbs_add_le _ _).trans (Nat.add_le_add ih.1 ik.1), ?_⟩
    intro h
    by_cases e : P m
    · exact e
    · have h₁ := (not_ne_iff.mp (mt ih.2 e))
      have h₂ := (not_ne_iff.mp (mt ik.2 e))
      exact (h (by rw [h₁, h₂, zero_add])).elim
  | weaker _ e ih => exact ⟨ih.1.trans e, ih.2⟩

theorem del_spec {l m : List Addr} (h : del l m ≠ 0) :
    m ≠ [] ∧ m.Sublist l ∧ l.length = m.length + 1 := by
  have hm : m ≠ [] := by rintro rfl; exact h (del_nil l)
  rw [del, Finsupp.erase_ne hm] at h
  have hf := (attach_control (Assembly.Prism.ListBound.boundary l) m).2 h
  exact ⟨hm, Assembly.Prism.sublist hf, hf.length.symm⟩

theorem del_bound (l m : List Addr) : (del l m).natAbs ≤ l.length := by
  by_cases hm : m = []
  · subst m
    simp
  rw [del, Finsupp.erase_ne hm]
  exact (attach_control (Assembly.Prism.ListBound.boundary l) m).1

theorem del_square (l u : List Addr) :
    (∑ m ∈ (del l).support, del l m * del m u) = 0 := by
  by_cases hu : u = []
  · subst u
    simp
  have sq : Pos.pos Addr ℤ (del l) = 0 := by
    have h := Pos.pos_square (Finsupp.single l (1 : ℤ))
    rw [Pos.pos_single, ← Finsupp.single_add_erase [] (Pos.attach (1 : ℤ) (faces l)),
      map_add, Pos.pos_nil, zero_add] at h
    exact h
  have hs := congrArg (fun w : Pos.Row Addr ℤ => w u) sq
  change Pos.pos Addr ℤ (del l) u = (0 : Pos.Row Addr ℤ) u at hs
  rw [Pos.pos, Finsupp.liftAddHom_apply, Finsupp.sum_apply, Finsupp.sum,
    Finsupp.zero_apply] at hs
  refine Eq.trans (Finset.sum_congr rfl ?_) hs
  intro m _
  change del l m * del m u = Pos.attach (del l m) (faces m) u
  rw [attach_del _ _ hu, zsmul_eq_mul, Int.cast_id, mul_comm]

end HTFirst.R
