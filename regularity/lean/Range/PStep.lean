import Range.PJump
import Range.PVertical
import Range.PCut
import Range.PSides

/-! The last flag face cancels the signed differential of the input.
The terms deleting two successive facets vanish in pairs. -/
namespace HTRange.Descent
variable {p B h q : ℕ} {S : System p B} {s : Shape p B} (A : Descent S)

private theorem weighted {G : Type} [AddCommGroup G] {n : ℕ}
    (a : ℤ) (F T J : Fin n → G) :
    (∑ i : Fin n, (-1:ℤ)^i.val • (F i + a • T i + a • J i)) =
      (∑ i : Fin n, (-1:ℤ)^i.val • F i) + a • (∑ i : Fin n, (-1:ℤ)^i.val • T i) +
        a • (∑ i : Fin n, (-1:ℤ)^i.val • J i) := by
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_add,smul_add,smul_comm _ a (T i),smul_comm _ a (J i)]

private theorem sum_tail (α : Walk s h) (hq : α.last.dim = q+1)
    {x : (S.D s).A} (hx : x ∈ (S.D s).grade (q+1)) :
    (∑ i : Fin (q+2), (-1:ℤ)^i.val •
      A.tail (α.child S.hB hq i) (faceLin (S.D s) q i x)) =
      A.read α ((S.D s).d x) := by
  rw [d_eq_sum_faceLin hx,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  simp only [tail,Walk.child]
  erw [Walk.cut_snoc_last]

def Identity (q : ℕ) : Prop :=
  ∀ {h : ℕ} (α : Walk s h), α.last.dim = q →
    ∀ {x : (S.D s).A}, x ∈ (S.D s).grade q →
      S.Y.d (A.total q α x) = A.frontTerms q α x + (-1:ℤ)^h • A.tail α x +
        (-1:ℤ)^h • A.jumpTerms q α x

/-- Simultaneous recurrence in all flag lengths, including a singleton. -/
theorem identity (q : ℕ) : A.Identity (s:=s) q := by
  induction q with
  | zero =>
    intro h α _ x hx
    rw [(S.D s).grade_zero,AddSubgroup.mem_bot] at hx
    subst x
    simp
  | succ q ih =>
    intro h α hq x hx
    have ht : q+1+h ≤ p+1 := by rw [←hq]; exact α.toFlag.last_add_le
    have hi (i : Fin (q+2)) := ih (α.child S.hB hq i) (α.child_dim S.hB hq i)
      (faceLin_grade i hx)
    rw [A.total_succ α hq x,map_add,A.d_read α (by omega) ht hx,map_sum]
    simp only [map_zsmul,hi]
    rw [weighted,A.sum_tail α hq hx,A.sum_jump α hq hx,smul_zero,add_zero,
      pow_succ' (-1:ℤ) h,mul_smul,neg_one_smul]
    calc
      _ = (A.sides α x + (∑ i : Fin (q+2), (-1:ℤ)^i.val •
        A.frontTerms q (α.child S.hB hq i) (faceLin (S.D s) q i x))) +
        (-1:ℤ)^h • A.tail α x := by abel
      _ = _ := by rw [A.sum_sides α hq x]; abel

end HTRange.Descent
