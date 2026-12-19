import ThinInternalPaste

/-!
# Joint rate and support estimates for all copies

Finite sums suffice. Their cardinality consumes one exponential at
the copy weight E, uniformly in the choice of the subset of positions.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal.Track
open Rapid Filter Real Set Metric Assembly
open scoped ContDiff

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {a b : Weight I}
  (T : Track a b D) {i : I} {s : I → Finset ℕ}
  {x : Diff (D × P)} {R : ℝ}

def Valid (s : I → Finset ℕ) : Prop := ∀ i, ∀ j ∈ s i, j ≤ T.count i

omit [NormedSpace ℝ D] in
lemma valid_cost (hs : T.Valid s) : Moderate b.val (fun i => ((s i).card : ℝ)) := by
  refine ⟨fun i => Nat.cast_nonneg _,3,1,by norm_num,by norm_num,?_⟩
  intro i
  have h : s i ⊆ Finset.range (T.count i+1) :=
    fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (hs i j hj))
  have e : ((s i).card:ℝ) ≤ T.count i + (1:ℝ) := by
    exact_mod_cast (Finset.card_le_card h).trans_eq (Finset.card_range _)
  change ((s i).card:ℝ) ≤ 3 * exp (1 * b.val i)
  rw [one_mul]
  linarith [T.count_high i,one_le_exp (b.positive i).le]

lemma wave_smooth (i : I) (s : Finset ℕ) (x : Diff (D × P)) :
    ContDiff ℝ ∞ (T.wave i s x) :=
  ContDiff.sum (fun _ _ => (smooth_move x).comp (contDiff_id.sub contDiff_const))

lemma wave_bound (i : I) (s : Finset ℕ) {n : ℕ} {c : ℝ} (hx : Size (move x) n c) :
    Size (T.wave i s x) n (s.card*c) := by
  intro z k hk
  have h (j : ℕ) : ContDiffAt ℝ k (fun y => move x (y - T.jump P i j)) z :=
    ((smooth_move x).comp (contDiff_id.sub contDiff_const)).contDiffAt.of_le (by simp)
  unfold wave
  rw [iteratedFDeriv_fun_sum_apply (f:=fun j y => move x (y - T.jump P i j))
    (fun j _ => h j)]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (show (∑ _ ∈ s, c) ≤ s.card*c by simp)
  apply Finset.sum_le_sum
  intro j _
  rw [iteratedFDeriv_comp_sub]
  exact hx _ k hk

lemma wave_field (hs : T.Valid s) (x : arrays b D P) :
    Field T.collar (fun i => T.wave i (s i) (x.val i)) := by
  obtain ⟨w,hx⟩ := arrays_iff.mp x.property
  refine ⟨fun i => T.wave_smooth _ _ _,?_⟩
  intro n
  obtain ⟨c,hc,h⟩ := hx.decay.1 n
  have he := (T.valid_cost hs).cost (hc.relax w.faster.eventually_le)
    (fun i => (h i).nonneg)
  exact ⟨_,he.relax T.fast.eventually_le,fun i => T.wave_bound i _ (h i)⟩

lemma wave_out (hs : T.Valid s) (hx : Fixes (box D P (T.collar.val i) R) x)
    {z : D × P} (hz : z ∉ box D P (T.collar.val i) (R+1)) : T.wave i (s i) x z = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  apply sub_eq_zero.mpr
  apply hx
  intro he
  obtain ⟨h₁,h₂⟩ := box_iff.mp he
  apply hz
  apply box_iff.mpr
  constructor
  · have hj' : ‖(T.jump P i j).1‖ ≤ exp (-T.collar.val i) := T.jump_bound P (hs i _ hj)
    change ‖z.1 - (T.jump P i j).1‖ ≤ _ at h₁
    linarith [norm_le_norm_sub_add z.1 (T.jump P i j).1]
  · change ‖z.2 - 0‖ ≤ R at h₂
    rw [sub_zero] at h₂
    exact h₂.trans (le_add_of_nonneg_right zero_le_one)

lemma wave_support (hs : T.Valid s) (x : arrays b D P) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ i in cofinite,
      ∀ z ∉ box D P (T.collar.val i) R, T.wave i (s i) (x.val i) z = 0 := by
  obtain ⟨w,h⟩ := arrays_iff.mp x.property
  obtain ⟨R,hr,hR⟩ := h.supports
  refine ⟨R+1,by positivity,?_⟩
  filter_upwards [(w.faster.trans T.fast).eventually_le] with i hi
  exact fun _ hz => T.wave_out hs (fixes_le (hR i) (box_le hi hr le_rfl)) hz

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]

theorem realize_copies (hs : T.Valid s) (x : arrays b D P) :
    ∃ y : I → Diff (D × P), Over T.collar y ∧
      ∀ᶠ i in cofinite, act (y i) = T.paste i (s i) (x.val i) := by
  obtain ⟨R,hr,hR⟩ := T.wave_support hs x
  have hb : BoundedField (fun i => T.wave i (s i) (x.val i)) := by
    filter_upwards [hR] with i hi
    exact ⟨R,fun z hz => hi z (fun he => hz.not_ge
      (mem_closedBall_zero_iff.mp (box_ball (T.collar.nonneg _) hr he)))⟩
  obtain ⟨y,hy,he⟩ := (T.wave_field hs x).realize hb
  have hm : (thinRegion a D P).Fits T.collar y := by
    refine ⟨R,hr,?_⟩
    filter_upwards [he,hR] with i hi hj
    exact fun z hz => (hi z).trans (by rw [hj z hz,add_zero])
  obtain ⟨v,hv,h⟩ := compact_representative hy hm
  refine ⟨v,hv,?_⟩
  filter_upwards [h,he] with i hi hj
  exact funext fun z => (congrArg (fun e : Equiv.Perm (D × P) => e z) hi).trans (hj z)

end HaefligerThurston.ThinArray.Internal.Track
