import FirstOrder.RData
import FirstOrder.PEdge

/-! Endpoints of a positional or time edge in the horizontal chain complex. -/
noncomputable section
namespace HTFirst.R
open FiniteOrderTools FiniteOrderTools.Paths
open Refinement.Tuples Finsupp

/-- A positional edge starts at its first entry. A time edge starts at level i+1. -/
def src : Key → Key
  | ⟨i, [x, _], false⟩ => ⟨i, [x], false⟩
  | ⟨i, [x], true⟩ => ⟨i+1, [x], false⟩
  | _ => origin

/-- A positional edge ends at its second entry. A time edge ends at level i. -/
def dst : Key → Key
  | ⟨i, [_, y], false⟩ => ⟨i, [y], false⟩
  | ⟨i, [x], true⟩ => ⟨i, [x], false⟩
  | _ => origin

private theorem hor_two (i : ℕ) (x y : Addr) :
    Key.hor ⟨i, [x,y], false⟩ =
      single ⟨i, [y], false⟩ 1 - single ⟨i, [x], false⟩ 1 := by
  have hd : del [x,y] = single [y] 1 - single [x] 1 := by
    simp only [del, faces_cons, faces_nil, map_zero, sub_zero, prepend_word,
      map_sub, Pos.attach_word]
    exact erase_of_notMem_support (by simp)
  change embDomain (loc i false) (del [x,y]) = _
  rw [hd]
  refine (map_sub (embDomain.addMonoidHom (loc i false))
    (single [y] (1:ℤ)) (single [x] 1)).trans ?_
  exact congrArg₂ (· - ·) (embDomain_single (loc i false) [y] 1)
    (embDomain_single (loc i false) [x] 1)

theorem edge_bd {a : Key} (ha : a.l ≠ []) (hd : a.deg = 1) :
    a.bd = single (dst a) 1 - single (src a) 1 := by
  rcases a with ⟨i, _ | ⟨x, l⟩, b⟩
  · exact (ha rfl).elim
  cases b with
  | false =>
    have h : l.length = 1 := by simpa [Key.deg] using hd
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp h
    simp [Key.bd, hor_two, Key.tim, dst, src]
  | true =>
    have h : l = [] := by simpa [Key.deg] using hd
    subst l
    simp [Key.bd, Key.hor, del, faces_cons, Pos.attach_word, Key.tim, dst, src]

/-- Restrict to live edges. Inactive keys have zero rows and genuine loops
cancel before the matching decomposition. -/
theorem r_split {G M : Type} [AddCommGroup G] [AddCommGroup M] {y : Fam G}
    (D : Horizontal Key) (hd : D.deg = Key.deg) (hr : D.row = row y) (x : Key → M) :
    ∃ k : ℕ, ∃ U : Fin k → Set Key,
      (∀ i, Set.InjOn src (U i) ∧ Set.InjOn dst (U i)) ∧
      D.gather (Assembly.clip {e | D.deg e = 1} x) =
        ∑ i, (Function.extend (fun e : ↥(U i) => dst e) (fun e => x e) 0 -
              Function.extend (fun e : ↥(U i) => src e) (fun e => x e) 0) := by
  classical
  refine D.edge_split (E := {e | Live y e ∧ D.deg e = 1}) (s := src) (t := dst) ?_ ?_ x
  · rintro e ⟨he, hedeg⟩
    refine ⟨hedeg, ?_⟩
    rw [hr, row, ite_eq_left he]
    rw [hd] at hedeg
    obtain ⟨_, _, hu⟩ := he
    exact edge_bd hu.1 hedeg
  · intro e he hedeg
    rw [hr, row, ite_eq_right (fun hl => he ⟨hl, hedeg⟩)]

end HTFirst.R
