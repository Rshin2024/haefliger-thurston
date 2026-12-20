import FiniteDirect.AffinePlotSubdivision

/-!
# Midpoint subdivision halves the diameter of parameter pairs

The center triangle uses the reversed list of coordinates. All four
affine contractions have constant 1/2 in the ambient sup norm.
-/

noncomputable section
namespace FiniteOrderTools.AffinePlot.Subdivision
open Rapid Finsupp Set Metric

lemma mid_self (x : Point 2) : midpoint x x = x := by
  apply Subtype.ext
  change (1/2:ℝ) • x.val + (1/2:ℝ) • x.val = _
  rw [← add_smul]
  norm_num

lemma mid_swap (x y : Point 2) : midpoint x y = midpoint y x := Subtype.ext (add_comm _ _)

def Half (v : Fin 3 → Point 2) :=
  ∀ t u, dist (bary v t).val (bary v u).val ≤ (1/2) * dist t.val u.val

lemma corner_form {v : Fin 3 → Point 2} (p : Point 2)
    (h : ∀ j, v j = midpoint p (corner j)) (t : Point 2) :
    (bary v t).val = (1/2:ℝ) • p.val + (1/2:ℝ) • t.val := by
  change mix (fun i => (v i).val) t.val = _
  rw [mix_apply]
  have ht (i) : t.val i • (v i).val =
      (1/2:ℝ) • (t.val i • p.val) + (1/2:ℝ) • (t.val i • (corner i).val) := by
    rw [h]
    change t.val i • ((1/2:ℝ) • p.val + (1/2:ℝ) • (corner i).val) = _
    module
  simp_rw [ht]
  rw [Finset.sum_add_distrib,← Finset.smul_sum,← Finset.smul_sum,
    ← Finset.sum_smul,weights,one_smul]
  have he : ∑ i, t.val i • (corner i).val = t.val := by
    rw [← mix_apply (fun i => (corner i).val)]
    exact congrArg Subtype.val (bary_identity t)
  rw [he]

lemma corner_half {v : Fin 3 → Point 2} (p : Point 2)
    (h : ∀ j, v j = midpoint p (corner j)) : Half v := by
  intro t u
  rw [corner_form p h,corner_form p h,dist_add_left,dist_eq_norm,← smul_sub,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),dist_eq_norm]

lemma half₀ : Half piece₀ := by
  apply corner_half A
  intro j
  fin_cases j
  · exact (mid_self A).symm
  · rfl
  · rfl

lemma half₁ : Half piece₁ := by
  apply corner_half B
  intro j
  fin_cases j
  · exact mid_swap A B
  · exact (mid_self B).symm
  · rfl

lemma half₂ : Half piece₂ := by
  apply corner_half C
  intro j
  fin_cases j
  · exact mid_swap A C
  · exact mid_swap B C
  · exact (mid_self C).symm

lemma central_at (t : Point 2) (i : Fin 3) :
    (bary central t).val i = (1-t.val i.rev)/2 := by
  have hw := weights t
  rw [Fin.sum_univ_three] at hw
  rw [bary_at,Fin.sum_univ_three]
  change t.val 0 * D.val i + t.val 1 * E₀.val i + t.val 2 * F.val i = _
  simp only [D,E₀,F,A,B,C,midpoint_apply]
  fin_cases i <;> norm_num [Pi.single_apply,Fin.rev,Fin.ext_iff] <;> linarith!

lemma half_center : Half central := by
  intro t u
  apply (dist_pi_le_iff (by positivity : 0 ≤ (1/2:ℝ)*dist t.val u.val)).mpr
  intro i
  have h := (dist_pi_le_iff dist_nonneg).mp (le_refl (dist t.val u.val)) i.rev
  rw [central_at,central_at,Real.dist_eq]
  rw [Real.dist_eq] at h
  rw [show (1-t.val i.rev)/2 - (1-u.val i.rev)/2 =
    -(t.val i.rev-u.val i.rev)/2 by ring,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {b m k : ℕ} {σ : Plot E 2}

lemma halve {v : Fin 3 → Point 2} (hv : Half v) (h : AtLevel b m (k+1) σ) :
    AtLevel b m k (σ.pull v) := by
  intro t u htu
  rw [Plot.pull_ratio]
  apply h
  rw [pow_succ']
  exact (hv t u).trans (mul_le_mul_of_nonneg_left htu (by norm_num))

def region (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (b m k : ℕ) : Set (Plot E 2) := {σ | AtLevel b m k σ}

lemma subdivide_level (h : AtLevel b m (k+1) σ) :
    subdivide (atom σ) ∈ supported ℤ ℤ (region E b m k) := by
  rw [subdivide_atom]
  let S := supported ℤ ℤ (region E b m k)
  have one {v : Fin 3 → Point 2} (hv : Half v) : atom (σ.pull v) ∈ S :=
    single_mem_supported ℤ 1 (show σ.pull v ∈ region E b m k from halve hv h)
  exact S.sub_mem (S.add_mem (S.add_mem (one half₀) (one half₁)) (one half₂)) (one half_center)

lemma subdivide_supported (v : Chain E 2)
    (h : v ∈ supported ℤ ℤ (region E b m k)) :
    (⇑subdivide)^[k] v ∈ supported ℤ ℤ (region E b m 0) := by
  induction k generalizing v with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (supported_linear subdivide v (fun σ hσ => subdivide_level (h hσ)))

omit [FiniteDimensional ℝ E] in
lemma finite_ball (v : Chain E 2) :
    ∃ b : ℕ, ∀ σ ∈ v.support, ∀ t, Inside (σ.val t).val b := by
  choose r hr using fun σ : Plot E 2 => σ.support
  obtain ⟨b,hb⟩ := (v.support.image r).exists_le
  refine ⟨b,?_⟩
  intro σ hσ t x hx
  have hl : r σ ≤ b := hb _ (Finset.mem_image_of_mem r hσ)
  exact hr σ t x ((Nat.cast_le.mpr hl).trans_lt hx)

lemma uniform_level (v : Chain E 2) (hb : ∀ σ ∈ v.support, ∀ t, Inside (σ.val t).val b)
    (m : ℕ) : ∃ k, v ∈ supported ℤ ℤ (region E b m k) := by
  choose! d hd using fun σ hσ => reaches_level σ (hb σ hσ) m
  obtain ⟨k,hk⟩ := (v.support.image d).exists_le
  refine ⟨k,?_⟩
  intro σ hσ
  exact (hd σ hσ).mono (hk _ (Finset.mem_image_of_mem d hσ))

theorem small_representative (v : Chain E 2) (hv : d₂ v = 0) :
    ∃ b : ℕ, ∀ m : ℕ, ∃ w : Chain E 2, d₂ w = 0 ∧
      (∀ σ ∈ w.support, AtLevel b m 0 σ) ∧ ∃ t : Chain E 3, d₃ t = w-v := by
  obtain ⟨b,hb⟩ := finite_ball v
  refine ⟨b,?_⟩
  intro m
  obtain ⟨k,hk⟩ := uniform_level v hb m
  obtain ⟨hc,ht⟩ := subdivide_iterate v hv k
  have he := subdivide_supported v hk
  exact ⟨_,hc,fun _ hσ => he hσ,ht⟩

end FiniteOrderTools.AffinePlot.Subdivision
