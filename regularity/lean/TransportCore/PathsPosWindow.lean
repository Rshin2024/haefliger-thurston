import TransportCore.PathsPosCorrect
import TransportCore.PathsPropagation

/-!
# Coding a bounded neighborhood of one stage

Only old positions in a fixed window are recoded. Their original
stage and serial number are recovered exactly. All fresh positions
are assigned to the stage of the old coefficient under correction.
-/

noncomputable section
namespace FiniteOrderTools.Paths.Pos
open Refinement Refinement.Tuples
open scoped Classical

abbrev Address := ℕ × ℕ

variable {A : Type} [AddCommGroup A] {T U : A → Prop}
  {k j q R M F D : ℕ} {p : Address}

def window (R k : ℕ) := Finset.Icc (k-R) (k+R)

lemma in_window : j ∈ window R k ↔ Near R k j := by
  rw [window,Finset.mem_Icc,Near];omega

lemma window_size (R k : ℕ) : (window R k).card ≤ 2*R+1 := by
  rw [window,Nat.card_Icc];omega

def within (k R M : ℕ) (p : Address) := Near R k p.1 ∧ p.2≤M

def Located (k R M q : ℕ) (l : List Address) :=
  l.length=q+1 ∧ ∀ p ∈ l, within k R M p

def table (k R M : ℕ) : Finset Address := window R k ×ˢ Finset.range (M+1)

lemma in_table : p ∈ table k R M ↔ within k R M p := by
  rw [table,Finset.mem_product,in_window,Finset.mem_range,Nat.lt_succ_iff,within]

def size (R M : ℕ) := (2*R+1)*(M+1)

lemma table_size (k R M : ℕ) : (table k R M).card ≤ size R M := by
  rw [table,Finset.card_product,Finset.card_range]
  exact Nat.mul_le_mul_right _ (window_size R k)

def index (k R M : ℕ) (p : Address) :=
  if p.2≤M then orderNo (table k R M) p else p.2-(M+1)

def unpack (k R M : ℕ) (i : ℕ) : Address :=
  if h : i < (table k R M).card then
    ((table k R M).equivFin.symm ⟨i,h⟩).val else (k,i+(M+1))

lemma unpack_index (v : within k R M p) : unpack k R M (index k R M p) = p := by
  have t := in_table.mpr v
  rw [index,ite_eq_left v.2,unpack,dite_eq_left (orderNo_lt t)]
  have r : (⟨orderNo (table k R M) p,orderNo_lt t⟩ : Fin (table k R M).card) =
      (table k R M).equivFin ⟨p,t⟩ := by
    apply Fin.ext
    simp only [orderNo,dite_eq_left t]
  rw [r]
  exact congrArg Subtype.val ((table k R M).equivFin.symm_apply_apply ⟨p,t⟩)

lemma index_unpack (k R M i : ℕ) : index k R M (unpack k R M i) = i := by
  rw [unpack]
  split
  · rename_i b
    let a := (table k R M).equivFin.symm ⟨i,b⟩
    have w := in_table.mp a.property
    rw [index,ite_eq_left w.2,orderNo,dite_eq_left a.property]
    exact congrArg Fin.val ((table k R M).equivFin.apply_symm_apply ⟨i,b⟩)
  · simp [index];omega

lemma index_small (v : within k R M p) : index k R M p ≤ size R M := by
  rw [index,ite_eq_left v.2]
  exact (orderNo_lt (in_table.mpr v)).le.trans (table_size _ _ _)

lemma unpack_near (k R M : ℕ) {i b : ℕ} (e : i≤b) :
    within k R (b+(M+1)) (unpack k R M i) := by
  rw [unpack]
  split
  · rename_i h
    have a := in_table.mp ((table k R M).equivFin.symm ⟨i,h⟩).property
    exact ⟨a.1,a.2.trans (by omega)⟩
  exact ⟨Near.self _ _,Nat.add_le_add_right e _⟩

def cap (q F R D M : ℕ) :=
  Cube.jointWidth q (size R M) (F*M) (F*D) +
    (Cube.jointRange q (size R M) (F*M) (F*D) + (M+1))

lemma cap_mono (m : ℕ) (e : M ≤ m) {l : List Address}
    (u : Located k R M q l) : Located k R m q l :=
  ⟨u.1,fun p h => ⟨(u.2 p h).1,(u.2 p h).2.trans e⟩⟩

lemma radius_mono {m : ℕ} (e : R ≤ m) {l : List Address}
    (u : Located k R M q l) : Located k m M q l :=
  ⟨u.1,fun p h => ⟨(u.2 p h).1.widen e,(u.2 p h).2⟩⟩

abbrev Bound (k R M q D : ℕ) (T : A → Prop) := Cost (Located k R M q) T (allot M D)

theorem correct (s : Splits T U F) {z : Row Address A}
    (b : Bound k R M q D T z) (a : pos Address A z = 0) :
    ∃ y, pos Address A y = z ∧ Bound k R (cap q F R D M) (q+1) (Cube.incidence q (F*D)) U y := by
  have l : ∀ xs, Located k R M q xs → ∀ p ∈ xs, unpack k R M (index k R M p) = p :=
    fun _ t p e => unpack_index (t.2 p e)
  have p : Cost (Cube.Source q (size R M)) T (allot M D) (move (index k R M) z) := by
    apply b.move _ (unpack k R M) l
    intro xs t
    refine ⟨by rw [List.length_map,t.1],?_⟩
    intro i hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
    exact index_small (t.2 _ hv)
  obtain ⟨y,h,t⟩ := integer_correct s p (by rw [move_chain,a,map_zero])
  refine ⟨move (unpack k R M) y,?_,?_⟩
  · rw [move_chain,h];exact b.move_back _ _ l
  refine (t.move (Q:=Located k R (cap q F R D M) (q+1)) (unpack k R M)
    (index k R M) (fun _ _ i _ => index_unpack _ _ _ i) ?_).raise
      (allot_le (Nat.le_add_right _ _) le_rfl)
  intro xs t
  refine ⟨by rw [List.length_map,t.1],?_⟩
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have r := unpack_near k R M (t.2 i hi)
  exact ⟨r.1,r.2.trans (Nat.le_add_left _ _)⟩

end FiniteOrderTools.Paths.Pos
