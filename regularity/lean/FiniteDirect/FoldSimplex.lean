import FiniteDirect.Order
import FiniteDirect.FoldStair
import FiniteDirect.TransportStatement
import FiniteCritical.HurFaces

/-! Apply one staircase to the cumulative coordinates of a simplex.
Equal consecutive coordinates stay equal, so every face is preserved. -/
noncomputable section
namespace FiniteTransport.Box.Fold
open scoped ContDiff Topology
open Set Filter

variable {N k : ℕ} {ε : ℝ}

def left (x : Parameters k) (i : Fin (k+1)) : ℝ := ∑ j, if j < i then x j else 0

def right (x : Parameters k) (i : Fin (k+1)) : ℝ := left x i + x i

lemma left_zero (x : Parameters k) : left x 0 = 0 := by simp [left]

lemma right_eq (x : Parameters k) (i : Fin (k+1)) :
    right x i = ∑ j, if j ≤ i then x j else 0 := by
  have h : (∑ j, if j = i then x j else 0) = x i := by simp
  rw [right,left,← h,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy j i with e|e|e
  · simp [e,e.ne,e.le]
  · subst j; simp
  simp [e.not_gt,e.ne',e.not_ge]

lemma right_last (t : Δ k) : right t.val (Fin.last k) = 1 := by
  rw [right_eq]
  simp only [Fin.le_last,ite_true,t.property.2]

lemma left_succ (x : Parameters k) (i : Fin k) : left x i.succ = right x i.castSucc := by
  rw [left,right_eq]
  apply Finset.sum_congr rfl
  intro j _
  simp only [show (j < i.succ) ↔ (j ≤ i.castSucc) from Nat.lt_succ_iff]

lemma left_bound (t : Δ k) (i : Fin (k+1)) : left t.val i ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg fun j _ => by split; exact t.property.1 _; exact le_rfl
  · exact (Finset.sum_le_sum (s := Finset.univ) (f := fun j => if j < i then t.val j else 0)
      (g := t.val) fun j _ => by split; exact le_rfl; exact t.property.1 _).trans_eq t.property.2

lemma right_bound (t : Δ k) (i : Fin (k+1)) : right t.val i ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact add_nonneg (left_bound t i).1 (t.property.1 i)
  rw [right_eq]
  apply le_trans _ t.property.2.le
  exact Finset.sum_le_sum fun _ _ => by split; exact le_rfl; exact t.property.1 _

lemma left_smooth (i : Fin (k+1)) : ContDiff ℝ ∞ (fun x : Parameters k => left x i) := by
  unfold left
  apply ContDiff.sum
  intro j _
  by_cases h : j < i
  · simp only [ite_eq_left h]
    exact (ContinuousLinearMap.proj j : Parameters k →L[ℝ] ℝ).contDiff
  simp only [ite_eq_right h]
  exact contDiff_const

lemma right_smooth (i : Fin (k+1)) : ContDiff ℝ ∞ (fun x : Parameters k => right x i) :=
  (left_smooth i).add (ContinuousLinearMap.proj i : Parameters k →L[ℝ] ℝ).contDiff

namespace Stair
variable (S : Stair N ε)

def raw (a : Fin N) (x : Parameters k) : Parameters k :=
  fun j => S.f a (right x j) - S.f a (left x j)

lemma raw_smooth (a : Fin N) : ContDiff ℝ ∞ (S.raw (k := k) a) := by
  apply contDiff_pi.mpr
  intro j
  exact ((S.smooth a).comp (right_smooth j)).sub ((S.smooth a).comp (left_smooth j))

lemma raw_sum (a : Fin N) (t : Δ k) : ∑ j, S.raw a t.val j = 1 := by
  unfold raw
  rw [Finset.sum_sub_distrib,Fin.sum_univ_castSucc,Fin.sum_univ_succ (fun i => S.f a (left t.val i)),
    right_last, left_zero, S.zero, S.one]
  simp only [left_succ]
  ring

def twist (a : Fin N) (t : Δ k) : Δ k := by
  refine ⟨S.raw a t.val,fun j => ?_,S.raw_sum a t⟩
  exact sub_nonneg.mpr (S.mono a (le_add_of_nonneg_right (t.property.1 j)))

lemma twist_close (hε : 0 < ε) (a : Fin N) (t : Δ k) : ‖(S.twist a t).val - t.val‖ < 2*ε := by
  rw [pi_norm_lt_iff (by positivity)]
  intro j
  change ‖S.f a (right t.val j) - S.f a (left t.val j) - t.val j‖ < 2*ε
  have hx := abs_lt.mp (S.close a _ (left_bound t j))
  have hy := abs_lt.mp (S.close a _ (right_bound t j))
  unfold right at hy ⊢
  rw [Real.norm_eq_abs,abs_lt]
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

open FiniteOrderTools.Hur (insert_zero insert_other)

lemma twist_insert (a : Fin N) (t : Δ k) (i : Fin (k+2)) :
    S.twist a (stdSimplex.map i.succAbove t) = stdSimplex.map i.succAbove (S.twist a t) := by
  let u := FiniteOrderTools.Hur.insert i t
  have he (j : Fin (k+1)) : left u.val (i.succAbove j) = left t.val j := by
    unfold left u
    rw [Fin.sum_univ_succAbove _ i]
    simp [Fin.succAbove_lt_succAbove_iff]
  change S.twist a u = FiniteOrderTools.Hur.insert i (S.twist a t)
  apply Subtype.ext
  funext j
  change S.raw a u.val j = _
  cases j using Fin.succAboveCases i
  · rw [insert_zero,raw,right,show u.val i = 0 from insert_zero i t,add_zero,sub_self]
  rename_i j
  rw [insert_other,raw,right,he,show u.val (i.succAbove j) = _ from insert_other i t j]
  rfl

lemma locally_constant (t : Δ k) (hN : 2*(k+1) < N) :
    ∃ a : Fin N, ∀ᶠ u in 𝓝 t, S.twist a u = S.twist a t := by
  let y (v : Bool × Fin (k+1)) := if v.1 then right t.val v.2 else left t.val v.2
  have h : ∃ a : Fin N, ∀ v, FlatAt (S.f a) (y v) := by
    by_contra! ha
    choose j hj using ha
    have he : Function.Injective j := by
      intro a b e
      exact S.separate _ _ _ (hj a) (e.symm ▸ hj b)
    have hm := Fintype.card_le_of_injective j he
    simp only [Fintype.card_fin,Fintype.card_prod,Fintype.card_bool] at hm
    exact hN.not_ge hm
  obtain ⟨a,ha⟩ := h
  refine ⟨a,?_⟩
  have hr (j : Fin (k+1)) : ∀ᶠ u in 𝓝 t, S.f a (right u.val j) = S.f a (right t.val j) :=
    (((right_smooth j).continuous.comp continuous_subtype_val).tendsto t).eventually (ha (true,j))
  have hl (j : Fin (k+1)) : ∀ᶠ u in 𝓝 t, S.f a (left u.val j) = S.f a (left t.val j) :=
    (((left_smooth j).continuous.comp continuous_subtype_val).tendsto t).eventually (ha (false,j))
  filter_upwards [eventually_all.mpr hr,eventually_all.mpr hl] with u hr' hl'
  exact Subtype.ext (funext fun j => congrArg₂ (· - ·) (hr' j) (hl' j))

end Stair
end FiniteTransport.Box.Fold
