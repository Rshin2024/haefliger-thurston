import Peak.LGate
import Peak.LRep
import Peak.CEntry

/-!
# Agreement of representatives across nearby active masks

Each endpoint of a tested pair moves by at most n+1 after multiplication
by the band. The strict gap between the two gates excludes a change of
bit, even at the allowed distance threshold. No finiteness hypothesis
on the family of actors is needed.
-/

namespace Peak.Layer

variable {d : Shape} {ι : Type} {n k : ℕ}

private theorem true_bound {f : ι → D d} {y : E d} {i j : ι}
    (h : gate true (input n k f y (i,j)) ≠ 0) :
    band n k * dist (f i y) (f j y) < 2 * ((n:ℝ)+1) := by
  have ht : min 8 (band n k / ((n:ℝ)+1) * dist (f i y) (f j y)) < 2 := gate_near h
  have he := (min_lt_iff.mp ht).resolve_left (by norm_num)
  rw [div_mul_eq_mul_div] at he
  exact (div_lt_iff₀ (by positivity)).mp he

private theorem false_bound {f : ι → D d} {y : E d} {i j : ι}
    (h : gate false (input n k f y (i,j)) ≠ 0) :
    4 * ((n:ℝ)+1) < band n k * dist (f i y) (f j y) := by
  have ht : 4 < min 8 (band n k / ((n:ℝ)+1) * dist (f i y) (f j y)) := gate_far h
  have he := ht.trans_le (min_le_right _ _)
  rw [div_mul_eq_mul_div] at he
  exact (lt_div_iff₀ (by positivity)).mp he

theorem near {b : ι × ι → Bool} {f : ι → D d} {y : E d}
    (h : ∀ p, gate (b p) (input n k f y p) ≠ 0) {i j : ι}
    (e : rep b i = rep b j) :
    band n k * dist (f i y) (f j y) ≤ 2 * ((n:ℝ)+1) := by
  have hi := h (i,j)
  rw [(rep_iff h i j).mp e] at hi
  exact (true_bound hi).le

theorem far {b : ι × ι → Bool} {f : ι → D d} {y : E d}
    (h : ∀ p, gate (b p) (input n k f y p) ≠ 0) {i j : ι}
    (e : rep b i ≠ rep b j) :
    4 * ((n:ℝ)+1) ≤ band n k * dist (f i y) (f j y) := by
  have hi := h (i,j)
  cases hb : b (i,j) with
  | true => exact (e ((rep_iff h i j).mpr hb)).elim
  | false =>
    rw [hb] at hi
    exact (false_bound hi).le

private theorem no_switch {C : ℝ} {f : ι → D d} (hc : ∀ i, ctrl C (f i))
    (hn : C + 1 ≤ (n:ℝ)+1) {y y' : E d}
    (hy : band n k * dist y y' ≤ 1) {i j : ι}
    (h : gate true (input n k f y (i,j)) ≠ 0)
    (h' : gate false (input n k f y' (i,j)) ≠ 0) : False := by
  have hb : 0 ≤ band n k := by unfold band wh; positivity
  have move (a : ι) : band n k * dist (f a y) (f a y') ≤ (n:ℝ)+1 := by
    calc
      _ ≤ band n k * (((n:ℝ)+1) * dist y y') :=
        mul_le_mul_of_nonneg_left
          (((hc a).dist_le y y').trans (mul_le_mul_of_nonneg_right hn dist_nonneg)) hb
      _ = ((n:ℝ)+1) * (band n k * dist y y') := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hy
  have tri := (dist_triangle (f i y') (f i y) (f j y')).trans
    (add_le_add_right (dist_triangle (f i y) (f j y) (f j y')) _)
  rw [dist_comm (f i y') (f i y)] at tri
  have ht := mul_le_mul_of_nonneg_left tri hb
  rw [mul_add,mul_add] at ht
  linarith [move i,move j,true_bound h,false_bound h']

theorem agree {C : ℝ} {f : ι → D d} (hc : ∀ i, ctrl C (f i)) (hn : C + 1 ≤ (n:ℝ)+1)
    {b b' : ι × ι → Bool} {y y' : E d}
    (hy : band n k * dist y y' ≤ 1)
    (h : ∀ p, gate (b p) (input n k f y p) ≠ 0)
    (h' : ∀ p, gate (b' p) (input n k f y' p) ≠ 0) :
    rep b = rep b' := by
  apply congrArg rep
  funext p
  obtain ⟨i,j⟩ := p
  have a := h (i,j)
  have a' := h' (i,j)
  have hy' : band n k * dist y' y ≤ 1 := by rwa [dist_comm]
  cases hb : b (i,j) <;> cases hb' : b' (i,j)
  · rfl
  · rw [hb] at a
    rw [hb'] at a'
    exact (no_switch hc hn hy' a' a).elim
  · rw [hb] at a
    rw [hb'] at a'
    exact (no_switch hc hn hy a a').elim
  · rfl

end Peak.Layer
