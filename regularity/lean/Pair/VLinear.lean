import Pair.VRead

/-! Weighted evaluation of a column preserves pointwise linear relations on its rows. -/

noncomputable section
namespace HTPair.V
open HTOrbit.V MeasureTheory

variable {G J Y Z : Type} [Group G] [Countable G]
    [MeasurableSpace Y] [MeasurableSpace Z] {ν : Measure Y} {σ : Measure Z}
    {s : Space G} {K : J → s.X → G → ℝ} {E : J → Set s.X}
    (f : Fiber s ν σ) (h : Rows s K) (b : Trunc s K Set.univ E)

private theorem weighted_entry (y : Y) (j : J) (u : G) (z : Z)
    (a : s.O (f.point (y,z))) :
    f.weight u y z * h.row j (f.point (y,z)) (s.rep _ u) a = f.raw K j u y z a.val := by
  have he := h.kernel_rep j (f.point (y,z)) u a.val
  rw [s.rep_val] at he
  rw [h.row_apply, he]
  rfl

theorem eval_tsum (y : Y) (m : ℕ) (j : J) (u : G) (z : Z) :
    eval f h b y m j u z = ∑' a : s.O (f.point (y,z)),
      f.raw K j u y z a.val * b.vec m (f.point (y,z)) a := by
  unfold eval reading
  dsimp only
  rw [inner_tsum, ← tsum_mul_left]
  exact tsum_congr fun a => by rw [← weighted_entry f h, mul_assoc]

include h in
theorem eval_summable (y : Y) (m : ℕ) (j : J) (u : G) (z : Z) :
    Summable (fun a : s.O (f.point (y,z)) =>
      f.raw K j u y z a.val * b.vec m (f.point (y,z)) a) := by
  have hs := inner_summable (h.row j (f.point (y,z)) (s.rep _ u)) (b.vec m (f.point (y,z)))
  refine (hs.mul_left (f.weight u y z)).congr fun a => ?_
  rw [← weighted_entry f h, mul_assoc]

theorem eval_zero (y : Y) (m : ℕ) (j : J) (u : G) (z : Z)
    (hz : ∀ a, f.raw K j u y z a = 0) :
    eval f h b y m j u z = 0 := by
  rw [eval_tsum]
  simp only [hz, zero_mul, tsum_zero]

theorem eval_eq (y : Y) (m : ℕ) (j : J) (u : G) (k : J) (v : G) (z : Z)
    (he : ∀ a, f.raw K j u y z a = f.raw K k v y z a) :
    eval f h b y m j u z = eval f h b y m k v z := by
  rw [eval_tsum, eval_tsum]
  exact tsum_congr fun a => by rw [he]

theorem eval_add (y : Y) (m : ℕ) (j : J) (u : G) (k : J) (v : G) (l : J) (a : G) (z : Z)
    (ha : ∀ w, f.raw K j u y z w = f.raw K k v y z w + f.raw K l a y z w) :
    eval f h b y m j u z = eval f h b y m k v z + eval f h b y m l a z := by
  rw [eval_tsum, eval_tsum, eval_tsum, ← (eval_summable f h b y m k v z).tsum_add
    (eval_summable f h b y m l a z)]
  exact tsum_congr fun w => by rw [ha, add_mul]

theorem eval_hit (y : Y) (m : ℕ) (j : J) (z : Z)
    (ho : ∀ a, ¬ f.tie y a 1 → f.raw K j 1 y z a = 0) :
    eval f h b y m j 1 z = f.raw K j 1 y z 1 * diag f b y m z := by
  rw [eval_tsum, tsum_eq_single (s.o (f.point (y,z)))]
  · rw [s.o_val]
    rfl
  · intro a ha
    have ht : ¬ f.tie y a.val 1 := by
      intro h'
      have he := (s.rep_eq _ _ _).mpr ((f.same y z _ _).mpr h')
      rw [s.rep_val] at he
      exact ha he
    rw [ho _ ht, zero_mul]

end HTPair.V
