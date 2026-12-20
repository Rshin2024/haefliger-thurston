import FiniteCritical.AlignRows

/-!
# Quantitative control of the row permutation

The root word is formed from the actual column tails. An error row
requires only 2m+1 small commutator pairs with 10m+2 signed letters each.
-/
noncomputable section
namespace Critical

open Equiv Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {r : ℕ} {R C ε : ℝ} {ι : Type*}

def budget (r m : ℕ) : ℝ := (((10*m+2 : ℕ):ℝ)+1) * letterCost r

lemma budget_ge (r m : ℕ) : 1 ≤ budget r m :=
  one_le_mul_of_one_le_of_one_le (by simp; positivity) (letter_one _)

lemma budget_pos (r m : ℕ) : 0 < budget r m := zero_lt_one.trans_le (budget_ge ..)

namespace Aligned

variable {A : ι → Perm E} {y : ℕ → Perm E} {u v : ℕ → ι → Perm E}

/-- The same cap works for the residual and for every letter of the
correction list. -/
theorem bound (h : Aligned r R C ε A y u v) (is : List ι)
    (hc : 1 ≤ C) (he : 0 ≤ ε) (lim : budget r is.length * C * ε < 1/2) (j : ℕ) :
    Small r R (scale (budget r is.length*C) ε j) (Transfer.rest is A v y j) ∧
    ∀ k, Small r R (scale (budget r is.length*C) ε j) (Transfer.pair is A u v k j).1 ∧
         Small r R (scale (budget r is.length*C) ε j) (Transfer.pair is A u v k j).2 := by
  have cp := zero_le_one.trans hc
  have hp := scale_nonneg cp he j
  have ha := scale_le (mul_nonneg (budget_pos r is.length).le cp) he j
  rw [scale_mul] at ha ⊢
  have hs : budget r is.length * scale C ε j ≤ 1 := ha.trans (by linarith)
  have next := scale_succ cp he j
  constructor
  · have B := Transfer.rest_bounds is A v y _ j (h.cap j)
      (fun i _ => ⟨h.rest j i,h.push_rest j i⟩)
    exact small_short hp hs (B.weaken (by omega))
  · intro k
    have H := Transfer.pair_bounds is A u v (Small r R (scale C ε j)) j
      (fun i _ => ⟨h.first j i,(h.rest (j+1) i).mono le_rfl next,
        h.push_first j i,(h.push_rest (j+1) i).mono le_rfl next⟩) k
    exact ⟨small_short hp hs H.1,small_short hp hs H.2⟩

end Aligned

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma Word.small_word {m : ℕ} {A B : Fin m → Perm E}
    (P : Perm E → Prop) (F : List (Perm E))
    (ha : ∀ i, P (A i)) (hb : ∀ i, P (B i)) :
    Word.Rep P F m (Word.word (List.finRange m) A B) := by
  refine ⟨(List.finRange m).map (fun i => (A i,B i)),by simp,?_,Word.eval_map _ _ _⟩
  intro t h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact .inl ⟨ha i,hb i⟩

open scoped commutatorElement

/-- Turn controlled rows and column tails into a finite word. The
shift and its support are both chosen in advance. -/
theorem Aligned.collapse [FiniteDimensional ℝ E] [Nontrivial E]
    {g : ι → Perm E} {y : ℕ → Perm E} {u v : ℕ → ι → Perm E}
    (h : Aligned r R C ε g y u v)
    (is : List ι) (row : ∀ j, y j = Word.word is g (u j) * y (j+1))
    (hr : 1 ≤ r) (hc : 1 ≤ C) (he : 0 ≤ ε)
    (lim : budget r is.length * C * ε < 1/2)
    {l : ℝ} {z : E} {T : Perm E}
    (hl : 0 < l) (hl' : l ≤ 1) (hR : 0 ≤ R)
    (hs : l * (‖z‖+R) < ‖z‖-R) (hq : 1/2 < l^(r-1))
    (ht : Shift.Track (closedBall (0:E) R) (Pack.frame z l hl) T) :
    AdmissibleAt E r (Pack.radius z R) (2 * (budget r is.length * C))
      (is.map g ++ [T]) (is.length + (1 + (2 * is.length + 1))) ε (y 0) := by
  let a := budget r is.length * C * ε
  let M := 2 * is.length + 1
  let P := Small (E:=E) r (Pack.radius z R) (2 * (budget r is.length * C) * ε)
  have hb := h.bound is hc he lim
  obtain ⟨U,A,B,eq,hU,hA,hB⟩ := Pack.bounded hl hl' hR hs hr
    (by norm_num : (0:ℝ)<1/2) hq ht (List.finRange M) (show a < 1 by unfold a; linarith)
    (show a < 1/2 from lim)
    (fun j => (hb j).1) (fun k j => ((hb j).2 k).1)
    (fun k j => ((hb j).2 k).2) (Transfer.step is g u v y h.col row)
  have hp : 0 ≤ a := hU.nonneg
  have hw : Word.Rep P (is.map g) is.length (Word.word is g (v 0)) := by
    apply Word.word_rep
    intro i _
    apply (h.rest 0 i).mono (Pack.radius_ge ..)
    have hv := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
      (zero_le_one.trans hc) (budget_ge r is.length)) he
    simp only [scale, pow_zero,mul_one]
    unfold a at hp
    linarith
  have hu : Word.Rep P [T] 1 ⁅U,T⁆ := by
    apply Word.Entry.rep
    exact .inr (.inr ⟨hU.mono le_rfl (by unfold a at hp ⊢; linarith),List.mem_cons_self⟩)
  have e : a/(1/2) = 2*(budget r is.length*C)*ε := by unfold a; ring
  have hx := Word.small_word (A:=A) (B:=B) P [T]
    (fun i => (hA i).mono le_rfl e.le) (fun i => (hB i).mono le_rfl e.le)
  rw [Transfer.rest] at eq
  rw [eq_comm,eq_inv_mul_iff_mul_eq] at eq
  rw [← eq]
  exact hw.mul_append (hu.mul hx)

end Critical
