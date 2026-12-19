import PrefixJetBounds
/-!
# Pairwise control of formal tuples

The coefficient envelope retains final precision while pairwise field
agreement uses the active central quotient. Projection and correction
are verified on actual time-evaluated periodic fields.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Graded.Stage
open Smooth Polynomial Finset Torus
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n N m : ℕ}
  {t h R S : ℝ} {x y z : Stage ι H n}

structure PairBound (N : ℕ) (t h R : ℝ) (x y : Stage ι H n) : Prop where
  left : Bound N t h R x
  right : Bound N t h R y
  near : Near (t^(n+2)*R) (field t x) (field t y)

omit [DecidableEq ι] in
lemma PairBound.symm (u : PairBound N t h R x y) : PairBound N t h R y x :=
  ⟨u.right,u.left,u.near.symm⟩

omit [DecidableEq ι] in
lemma PairBound.enlarge (u : PairBound N t h R x y) (ht : 0≤t) (e : R ≤ S) :
    PairBound N t h S x y :=
  ⟨u.left.enlarge ht e,u.right.enlarge ht e,
    u.near.mono (mul_le_mul_of_nonneg_left e (pow_nonneg ht _))⟩

omit [DecidableEq ι] in
lemma PairBound.trans (u : PairBound N t h R x y) (v : PairBound N t h S y z)
    (ht : 0≤t) (hr : 0≤R) (hs : 0≤S) : PairBound N t h (R+S) x z :=
  ⟨u.left.enlarge ht (le_add_of_nonneg_right hs),v.right.enlarge ht (le_add_of_nonneg_left hr),
    (u.near.trans v.near).mono (le_of_eq (mul_add _ _ _).symm)⟩

lemma PairBound.inv (u : PairBound N t h R x y) (ht : 0≤t) (hr : 0≤R) (hn : n+2 ≤ N) :
    PairBound N t h R x⁻¹ y⁻¹ := by
  refine ⟨u.left.inv ht hr hn,u.right.inv ht hr hn,fun p => ?_⟩
  rw [field,field,inv_jet,inv_jet,total_neg,total_neg,Pi.neg_apply,Pi.neg_apply,neg_sub_neg,norm_sub_rev]
  exact u.near p

lemma PairBound.correct (u : PairBound N t h R x y) (v : PairBound N t h R x z)
    (ht : 0<t) (hr : 0≤R) (hh : 0≤h) (hn : n+2 ≤ N) :
    PairBound N t h ((1+2*((n+2:ℕ):ℝ))*R) (corrected t x y) (corrected t x z) := by
  refine ⟨section_bound ht hr hh hn u.left u.right u.near,
    section_bound ht hr hh hn v.left v.right v.near,fun p => ?_⟩
  rw [agreement ht,agreement ht,sub_self,norm_zero];positivity

lemma Bound.size (u : Bound N t h R x) (hr : 0≤R) (a : ℕ) (ha : a ∈ Ico 1 (n+2)) :
    Small (overhead ι H.val R (n+2)) (x.jet a) :=
  ((x.valid.layer a ha).mono (layer_nominal (zero_le_one.trans H.property) ha)).low
    (nom_one H.property (by omega)) hr (fun i => (u i a ha).1)

lemma field_split (e : m ≤ n) (x : Stage ι H n) (t : ℝ) :
    field t x = field t (lower H ι e x) +
      ∑ a ∈ Ico (m+2) (n+2), t^a • x.jet a := by
  have he : field t (lower H ι e x) = ∑ a ∈ Ico 1 (m+2), t^a • x.jet a := by
    unfold field total
    apply Finset.sum_congr rfl;intro a ha;rw [lower_in _ _ _ ha]
  rw [he,Finset.sum_Ico_consecutive _ (by omega : 1 ≤ m+2) (by omega : m+2 ≤ n+2)]
  rfl

lemma Bound.tail (u : Bound N t h R x) (e : m≤n) (ht : 0≤t) (hu : t≤1) (hr : 0≤R) :
    Near (t^(m+2)*(((n+2:ℕ):ℝ)*overhead ι H.val R (n+2)))
      (field t x) (field t (Stage.lower H ι e x)) := by
  intro p
  rw [field_split e x t,Pi.add_apply,add_sub_cancel_left,Finset.sum_apply]
  have hv := overhead_nn ι (zero_le_one.trans H.property) hr (n+2)
  have a (j) (hj : j ∈ Ico (m+2) (n+2)) :
      ‖(t^j • x.jet j) p‖ ≤ t^(m+2)*overhead ι H.val R (n+2) := by
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (pow_nonneg ht _)]
    rw [mem_Ico] at hj
    exact mul_le_mul (pow_le_pow_of_le_one ht hu hj.1)
      (u.size hr j (mem_Ico.mpr (by omega)) p) (norm_nonneg _) (pow_nonneg ht _)
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_card_nsmul _ _ _ a).trans
  rw [nsmul_eq_mul,Nat.card_Ico,mul_left_comm (t^(m+2)) ((n+2:ℕ):ℝ)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)

theorem PairBound.lower (u : PairBound N t h R x y) (e : m≤n) (ht : 0≤t) (hu : t≤1) (hr : 0≤R) :
    PairBound N t h (R + 2*((n+2:ℕ):ℝ)*overhead ι H.val R (n+2))
      (Stage.lower H ι e x) (Stage.lower H ι e y) := by
  have hv := overhead_nn ι (zero_le_one.trans H.property) hr (n+2)
  have he : R ≤ R + 2*((n+2:ℕ):ℝ)*overhead ι H.val R (n+2) := le_add_of_nonneg_right (by positivity)
  refine ⟨(u.left.lower e).enlarge ht he,(u.right.lower e).enlarge ht he,?_⟩
  have a := u.near.mono (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one ht hu (by omega : m+2 ≤ n+2)) hr)
  exact (((u.left.tail e ht hu hr).symm.trans a).trans (u.right.tail e ht hu hr)).mono
    (le_of_eq (by ring))

end HaefligerThurston.Prefix.Graded.Stage
