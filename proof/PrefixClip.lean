import PrefixCubeTransport
/-!
# Removing outliers before transporting an effective witness

The error at grade a is proportional to t^(N-a). In the evaluated field
the factor t^a restores final precision N, uniformly over all grades.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Torus
open MeasureTheory Smooth Phase Finset
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {t H h R B : ℝ}
  {a N : ℕ} {X Z : Jet ι}

def clip (h : ℝ) (X : Jet ι) : Jet ι := fun a => select (a*h) (X a)
def overhead (ι : Type) [Fintype ι] (H R : ℝ) (N : ℕ) :=
  loss ι (nominal H N) * R

lemma overhead_nn (ι : Type) [Fintype ι] (hH : 0 ≤ H) (hr : 0 ≤ R) (N : ℕ) :
    0 ≤ overhead ι H R N :=
  mul_nonneg (zero_le_one.trans (basic ι (by unfold nominal;positivity : 0 ≤ nominal H N)).1) hr

lemma layer_nominal (hH : 0 ≤ H) (ha : a ∈ Ico 1 N) : a*H ≤ nominal H N := by
  have h := (mem_Ico.mp ha).2
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show a ≤ N-1 by omega)) hH

lemma clip_layer (hh : 0 ≤ h) (X : Jet ι) (a : ℕ) : Cube (a*h) (clip h X a) :=
  select_cube (by positivity) _

lemma clipped_modes (u : Effective t H h R N X)
    (ha : a ∈ Ico 1 N) (i : ι) (k : ι → ℤ) :
    ‖modes (clip h X a) i k‖ ≤ R := by
  rw [clip,select_modes]
  split
  · exact (u.fits i a ha).1 k
  · rw [norm_zero];exact (norm_nonneg _).trans ((u.fits i a ha).1 k)

lemma clipped_low (hH : 1 ≤ H) (hN : 2 ≤ N) (hh : 0 ≤ h) (h' : h ≤ H) (hr : 0 ≤ R)
    (u : Effective t H h R N X) (ha : a ∈ Ico 1 N) :
    Small (overhead ι H R N) (clip h X a) := by
  have e := (clip_layer hh X a).mono
    ((mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg a)).trans (layer_nominal (zero_le_one.trans hH) ha))
  exact e.low (nom_one hH hN) hr (clipped_modes u ha)

lemma clip_error (ht : 0 ≤ t) (hH : 1 ≤ H) (hN : 2 ≤ N) (hh : 0 ≤ h)
    (h' : h ≤ H) (hr : 0 ≤ R) (u : Effective t H h R N X) (ha : a ∈ Ico 1 N) :
    Near (t^(N-a)*overhead ι H R N) (X a) (clip h X a) := by
  have hh' := (clip_layer hh X a).mono (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg a))
  have e := ((u.layer a ha).sub hh').mono (layer_nominal (zero_le_one.trans hH) ha)
  have hm (i : ι) (k : ι → ℤ) : ‖modes (X a-clip h X a) i k‖ ≤ t^(N-a)*R := by
    rw [modes_sub (u.regular a ha).smooth.continuous hh'.smooth.continuous,clip,select_modes]
    split
    · rw [sub_self,norm_zero];positivity
    · rename_i hk;rw [sub_zero]
      exact (u.fits i a ha).2.1 k (lt_of_not_ge (mt (box_iff (by positivity)).mpr hk))
  have he := e.low (nom_one hH hN) (by positivity) hm
  exact he.mono (show loss ι (nominal H N) * (t^(N-a)*R) ≤ t^(N-a)*overhead ι H R N from
    le_of_eq (by unfold overhead;ring))

omit [DecidableEq ι] in
lemma total_near (ht : 0 ≤ t) (hb : 0 ≤ B)
    (he : ∀ a ∈ Ico 1 N, Near (t^(N-a)*B) (X a) (Z a)) :
    Near (t^N*(N*B)) (total t N X) (total t N Z) := by
  intro x
  rw [total,total,Finset.sum_apply,Finset.sum_apply,←Finset.sum_sub_distrib]
  have hm (a) (ha : a ∈ Ico 1 N) :
      ‖(t^a • X a) x - (t^a • Z a) x‖ ≤ t^N*B := by
    rw [Pi.smul_apply,Pi.smul_apply,←smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
    apply (mul_le_mul_of_nonneg_left (he a ha x) (pow_nonneg ht a)).trans
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le (mem_Ico.mp ha).2.le]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_card_nsmul _ _ _ hm).trans
  rw [nsmul_eq_mul,Nat.card_Ico,mul_left_comm (t^N) (N:ℝ)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N 1)) (by positivity)

theorem clip_total (ht : 0 ≤ t) (hH : 1 ≤ H) (hN : 2 ≤ N) (hh : 0 ≤ h)
    (h' : h ≤ H) (hr : 0 ≤ R) (u : Effective t H h R N X) :
    Near (t^N*(N*overhead ι H R N)) (total t N X) (total t N (clip h X)) :=
  total_near ht (overhead_nn ι (zero_le_one.trans hH) hr N)
    (fun _ ha => clip_error ht hH hN hh h' hr u ha)

end HaefligerThurston.Prefix.Torus
