import PrefixOrthogonal
/-!
# Uniform bilinear bound for the two finite character sums

The pairing with a bounded function costs only the total size of the two
frequency sets. The matrix uses k-j so its first derivative will act on one
or the other factor without changing the frequency support.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Phase.Blend
open MeasureTheory Smooth Evaluation
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {f : Space ι → ℂ} {s t : Finset (ι → ℤ)} {a b : (ι → ℤ) → ℂ} {M : ℝ}

omit [DecidableEq ι] in
lemma integrable {E : Type} [NormedAddCommGroup E]
    {u : Space ι → E} (hu : Continuous u) :
    Integrable u (volume.restrict (cell ι)) :=
  on_tile (ι:=ι) (f:=u) volume (standard ι) hu

omit [DecidableEq ι] in
lemma pairing (hf : Continuous f) (s t : Finset (ι → ℤ)) (a b : (ι → ℤ) → ℂ) :
    (∑ k ∈ s, ∑ j ∈ t, a k * b j * coeff f (k-j)) =
      ∫ x in cell ι, f x * (conj (polyChar s (fun k => conj (a k)) x) * polyChar t b x) := by
  let F := fun (k j : ι → ℤ) (x : Space ι) =>
    a k * b j * (char (-freq (k-j)) x * f x)
  have hc (k j) : Continuous (F k j) :=
    continuous_const.mul ((char_smooth _).continuous.mul hf)
  have he (k) : Continuous (fun x => ∑ j ∈ t, F k j x) :=
    continuous_finsetSum _ fun j _ => hc k j
  have eq : (fun x => f x * (conj (polyChar s (fun k => conj (a k)) x) * polyChar t b x)) =
      fun x => ∑ k ∈ s, ∑ j ∈ t, F k j x := by
    funext x
    rw [polyChar,polyChar,map_sum,Finset.sum_mul_sum];simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro k _
    apply Finset.sum_congr rfl;intro j _
    unfold F
    rw [freq_sub,neg_sub,sub_eq_add_neg,char_add,char_neg,map_mul,starRingEnd_self_apply]
    ring
  rw [eq,integral_finsetSum (f:=fun k x => ∑ j ∈ t, F k j x) s (fun k _ => integrable (he k))]
  apply Finset.sum_congr rfl;intro k _
  rw [integral_finsetSum (f:=F k) t (fun j _ => integrable (hc k j))]
  apply Finset.sum_congr rfl;intro j _
  unfold F
  rw [integral_const_mul];rfl

lemma pairing_bound (hf : Continuous f) (hm : 0 ≤ M) (h : ∀ x, ‖f x‖ ≤ M)
    (ha : ∀ k ∈ s, ‖a k‖ ≤ 1) (hb : ∀ j ∈ t, ‖b j‖ ≤ 1) :
    ‖∑ k ∈ s, ∑ j ∈ t, a k * b j * coeff f (k-j)‖ ≤
      M * (s.card+t.card:ℝ) * volume.real (cell ι) := by
  let P := polyChar s (fun k => conj (a k))
  let Q := polyChar t b
  have hp : Integrable (fun x => ‖P x‖^2) (volume.restrict (cell ι)) :=
    integrable ((poly_cont s _).norm.pow 2)
  have hq : Integrable (fun x => ‖Q x‖^2) (volume.restrict (cell ι)) :=
    integrable ((poly_cont t _).norm.pow 2)
  have e (x) : ‖f x * (conj (P x) * Q x)‖ ≤ M * (‖P x‖^2+‖Q x‖^2) := by
    rw [norm_mul,norm_mul,Complex.norm_conj]
    exact mul_le_mul (h x) (by nlinarith [sq_nonneg (‖P x‖-‖Q x‖)]) (by positivity) hm
  rw [pairing hf]
  apply (norm_integral_le_of_norm_le ((hp.add hq).const_mul M)
    (Filter.Eventually.of_forall e)).trans
  change (∫ x in cell ι, M * (‖P x‖^2+‖Q x‖^2)) ≤ _
  rw [integral_const_mul,integral_add hp hq,mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (energy_bound s (fun k => conj (a k)) (fun k hk => by rw [Complex.norm_conj];exact ha k hk))
    (energy_bound t b hb)) hm

def matrix (s t : Finset (ι → ℤ)) (f : Space ι → ℂ) (a b : (ι → ℤ) → ℂ) (x : Space ι) :=
  ∑ k ∈ s, ∑ j ∈ t, (a k * b j * coeff f (k-j)) * char (freq (k-j)) x

lemma matrix_bound (hf : Continuous f) (hm : 0 ≤ M) (h : ∀ x, ‖f x‖ ≤ M)
    (ha : ∀ k ∈ s, ‖a k‖ ≤ 1) (hb : ∀ j ∈ t, ‖b j‖ ≤ 1) (x : Space ι) :
    ‖matrix s t f a b x‖ ≤ M * (s.card+t.card:ℝ) * volume.real (cell ι) := by
  let A := fun k => a k * char (freq k) x
  let B := fun j => b j * char (-freq j) x
  have ha' (k) (hk : k ∈ s) : ‖A k‖ ≤ 1 := by
    unfold A; rw [norm_mul,char_norm,mul_one]
    exact ha k hk
  have hb' (j) (hj : j ∈ t) : ‖B j‖ ≤ 1 := by
    unfold B;rw [norm_mul,char_norm,mul_one];exact hb j hj
  have e : matrix s t f a b x = ∑ k ∈ s, ∑ j ∈ t, A k * B j * coeff f (k-j) := by
    apply Finset.sum_congr rfl;intro k _
    apply Finset.sum_congr rfl;intro j _
    unfold A B
    rw [freq_sub,sub_eq_add_neg (freq k) (freq j),char_add]
    ring
  rw [e]
  exact pairing_bound hf hm h ha' hb'

end HaefligerThurston.Prefix.Phase.Blend
