import FirstOrder.RVal
import FirstOrder.RBoundary
import FirstOrder.RDel

/-! Evaluate the two parts of a horizontal boundary on a positioned family. -/

noncomputable section
namespace HTFirst.R
open FiniteOrderTools.Paths
open FiniteOrderTools.Refinement.Tuples
open scoped Classical

variable {G : Type} [AddCommGroup G]

private def readHom (h : Bool) : G × G →+ G where
  toFun := readPair h
  map_zero' := by cases h <;> rfl
  map_add' := by intro x y; cases h <;> rfl

private theorem hor_sum (y : Fam G) (a : Key) (s : Finset Key)
    (hs : (y a.i).support.map (loc a.i a.h) ⊆ s) :
    ∑ b ∈ s, b.hor a • entry y b = pVal y a := by
  rw [← Finset.sum_subset hs]
  · rw [Finset.sum_map, pVal]
    by_cases h : a.l = []
    · simp [Key.hor_apply, h]
    rw [ite_eq_right h, Pos.pos, Finsupp.liftAddHom_apply,
      Finsupp.sum_apply, Finsupp.sum_apply, Finsupp.sum]
    change _ = readHom a.h (∑ l ∈ (y a.i).support, Pos.attach (y a.i l) (faces l) a.l a.i)
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [attach_del _ _ h, Finsupp.smul_apply, map_zsmul, Key.hor_apply,
      ite_eq_left (show (loc a.i a.h l).i = a.i ∧ (loc a.i a.h l).h = a.h from ⟨rfl,rfl⟩)]
    rfl
  · intro b _ hb
    rw [Key.hor_apply]
    split
    · rename_i he
      have hzero : y a.i b.l = 0 := by
        by_contra hn
        apply hb
        exact Finset.mem_map.mpr ⟨b.l, Finsupp.mem_support_iff.mpr hn,
          by rw [← he.1, ← he.2]; rfl⟩
      simp [entry, he.1, hzero, readPair]
    · rw [zero_smul]

private theorem tim_coeff (i : ℕ) (l : List Addr) (hl : l ≠ []) (b : Key) :
    b.tim ⟨i,l,false⟩ = (-1 : ℤ)^(l.length-1) *
        ((if b = ⟨i,l,true⟩ then 1 else 0) -
         (if i = 0 then 0 else if b = ⟨i-1,l,true⟩ then 1 else 0)) := by
  rcases b with ⟨k,m,h⟩
  cases h
  · simp [Key.tim_apply]
  · by_cases hm : m = l
    · subst m
      cases i <;> simp [Key.tim_apply, hl, eq_comm]
    · simp [Key.tim_apply, hm]

private theorem tim_sum (y : Fam G) (a : Key) (s : Finset Key)
    (h0 : (⟨a.i,a.l,true⟩ : Key) ∈ s)
    (h1 : (⟨a.i-1,a.l,true⟩ : Key) ∈ s) :
    ∑ b ∈ s, b.tim a • entry y b = tVal y a := by
  rcases a with ⟨i,l,h⟩
  cases h
  · by_cases hl : l = []
    · subst l
      simp [Key.tim_apply, tVal]
    simp only at h0 h1
    simp_rw [tim_coeff i l hl, mul_smul, sub_smul]
    rw [← Finset.smul_sum, Finset.sum_sub_distrib]
    by_cases hi : i = 0
    · subst i
      simp [ite_smul, Finset.sum_ite_eq', tVal, hl, h0]
    · simp [ite_smul, Finset.sum_ite_eq', hi, tVal, hl, h0, h1]
  · simp [Key.tim_apply, tVal]

private theorem row_smul (y : Fam G) (b a : Key) :
    row y b a • entry y b = b.bd a • entry y b := by
  by_cases hl : b.l = []
  · have hd : del b.l = 0 := by simp [hl, del, faces_nil]
    have hb : b.bd a = 0 := by
      rw [Key.bd_apply, Key.hor_apply, Key.tim_apply, hd]
      simp [hl]
    by_cases h : Live y b <;> simp [row, h, hb]
  by_cases he : entry y b = 0
  · simp [he]
  rw [row, ite_eq_left (live_of_entry hl he)]

theorem gather_entry (D : Horizontal Key) {y : Fam G} (hr : D.row = row y) (a : Key) :
    D.gather (entry y) a = pVal y a + tVal y a := by
  let s : Finset Key := D.incoming a ∪
    ((y a.i).support.map (loc a.i a.h) ∪ {⟨a.i,a.l,true⟩, ⟨a.i-1,a.l,true⟩})
  have hi : D.incoming a ⊆ s := Finset.subset_union_left
  have hp : (y a.i).support.map (loc a.i a.h) ⊆ s :=
    Finset.subset_union_left.trans Finset.subset_union_right
  have h0 : (⟨a.i,a.l,true⟩ : Key) ∈ s := by simp [s]
  have h1 : (⟨a.i-1,a.l,true⟩ : Key) ∈ s := by simp [s]
  rw [Horizontal.gather_apply, Finset.sum_subset hi]
  · simp_rw [hr, row_smul, Key.bd_apply, add_smul]
    rw [Finset.sum_add_distrib, hor_sum y a s hp, tim_sum y a s h0 h1]
  · intro b _ hb
    rw [not_ne_iff.mp (mt (D.covers b a) hb), zero_smul]

end HTFirst.R
