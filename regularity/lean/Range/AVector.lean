import Range.AVectorRead
import Range.ACollar

/-! Vector digit separation at the first discrepant row, including the
one-sided estimates for a change of collar. -/
noncomputable section
namespace HTRange.A
open FiniteTransport

variable {p n d B L J : ℕ} (s : Params p n d B L J) (P : Path d B L J)

namespace DigitVector

/-- Residue changes are detected on a private axis or by the first
discrepant row in the shared weighted sum. -/
lemma value_sep (j : ℕ) (a b : Addr p) (ha : Legal B a) (hb : Legal B b)
    (hj : j < a.1) (hj' : j < b.1) (hr : Res B j a b) (hn : ¬Res B (j+1) a b) :
    detect p L ≤ dist (value s P (j+1) a) (value s P (j+1) b) := by
  let S := Finset.univ.filter fun i : Fin p => a.2 i % B^(j+1) ≠ b.2 i % B^(j+1)
  have hS : S.Nonempty := by
    by_contra h
    apply hn
    intro i
    by_contra hi
    exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
  let i := S.min' hS
  have hi : a.2 i % B^(j+1) ≠ b.2 i % B^(j+1) :=
    (Finset.mem_filter.mp (S.min'_mem hS)).2
  have hprev (l : Fin p) (hl : l < i) : a.2 l % B^(j+1) = b.2 l % B^(j+1) := by
    by_contra h
    exact (not_le_of_gt hl) (S.min'_le l (Finset.mem_filter.mpr ⟨Finset.mem_univ l,h⟩))
  have hB : 2 ≤ B := le_trans (by decide : 2 ≤ 4) s.hB
  rcases read_res_sep P hB (ha i) (hb i) hj hj' (hr i) hi with ⟨l,hl⟩ | h
  · apply le_trans _ (coordinate_gap _ _ (axes s (.inl (i,l))))
    rw [private_value, private_value]
    exact (private_cost s).trans hl
  · apply le_trans _ (coordinate_gap _ _ (axes s (.inr ())))
    rw [common_value, common_value, weighted_sub]
    refine weighted_gap s _ i ?_ ?_ h
    · intro l hl
      exact sub_eq_zero.mpr (read_shared_eq P a.1 b.1 (hprev l hl))
    · intro l
      have h₁ := read_shared_bound P a.1 (j+1) (a.2 l)
      have h₂ := read_shared_bound P b.1 (j+1) (b.2 l)
      simp only [Pi.sub_apply]
      exact abs_le.mpr (by constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2])

lemma value_collar (j : ℕ) (a b : Addr p) (ha : Legal B a) (hb : Legal B b)
    (hj : j < a.1) (hj' : j < b.1) (hr : Res B j a b) (ht : status B j a ≠ status B j b) :
    ∃ i : Fin n, i ≠ axes s (.inr ()) ∧
      (4 ≤ |value s P j a i - value s P j b i| ∨
      (0 ≤ value s P j a i - value s P j b i ∧
        3 ≤ value s P (j+1) a i - value s P (j+1) b i) ∨
      (value s P j a i - value s P j b i ≤ 0 ∧
        value s P (j+1) a i - value s P (j+1) b i ≤ -3)) := by
  let : NeZero d := ⟨s.hd.ne'⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ht
  refine ⟨axes s (.inl (i,0)), (axes s).injective.ne (by simp), ?_⟩
  simp only [private_value]
  exact read_tag_sep P s.hB (ha i) (hb i) hj hj' (hr i) hi

lemma value_bottom (a b : Addr p) (ha : Legal B a) (hb : Legal B b)
    (h : a.1 = 0) (h' : b.1 = 0) (hn : a ≠ b) :
    4 ≤ dist (value s P 0 a) (value s P 0 b) := by
  let : NeZero d := ⟨s.hd.ne'⟩
  have he : a.2 ≠ b.2 := fun eq => hn (Prod.ext (h.trans h'.symm) eq)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  apply le_trans _ (coordinate_gap _ _ (axes s (.inl (i,0))))
  rw [private_value, private_value, h, h']
  have hB : 2 ≤ B := le_trans (by decide : 2 ≤ 4) s.hB
  exact read_endpoints P hB (by simpa only [h, pow_zero] using ha i)
    (by simpa only [h', pow_zero] using hb i) hi

end DigitVector

open DigitVector

/-- A digit vector for every admissible set of scales and scalar path. -/
theorem digits_exists (P : Path d B L J) : Nonempty (Digits s) := by
  have hB : 0 < B := lt_of_lt_of_le (by decide : 0 < 4) s.hB
  have hd := stepCost_pos P hB
  refine ⟨{
    F := value s P
    shared := axes s (.inr ())
    D := cost p P
    Dpos := by unfold cost; positivity
    bound := fun j a _ hj => value_bound s P j a hj
    depth := fun j a _ _ => value_depth s P j a
    depth_zero := fun a _ => value_depth_zero s P a
    step := fun j a i _ h _ => value_step s P j a i h
    same := value_same s P
    common := fun j a b _ _ _ _ h => value_common s P j a b h
    sep := value_sep s P
    collar := value_collar s P
    bottom := value_bottom s P }⟩

end HTRange.A
