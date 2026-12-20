import Peak.CAtomic
import Peak.CLogJet

/-! The full-order pullback is the singleton partition of the composition.
Every other term uses strictly fewer than d derivatives of the logarithm,
so it is a bounded Lipschitz multiplier. -/
noncomputable section
namespace Peak
open scoped ContDiff

variable {d : Shape}

private def part (p : OrderedFinpartition d.d) (g h : D d) (x : E d) :=
  (ftaylorSeries ℝ (fun y => Real.log |jac g y|) (h x)).compAlongOrderedFinpartition
    (ftaylorSeries ℝ (h : E d → E d) x) p

theorem uniformD.log_lip {g : Maps d} (hg : uniformD g) {K : ℝ}
    (hb : ∀ n (x : E d) j, j ≤ d.d →
      ‖iteratedFDeriv ℝ j (fun y => Real.log |jac (g n) y|) x‖ ≤ K)
    (n j : ℕ) (hj : j < d.d) (x y : E d) :
    ‖iteratedFDeriv ℝ j (fun y => Real.log |jac (g n) y|) x -
     iteratedFDeriv ℝ j (fun y => Real.log |jac (g n) y|) y‖ ≤ K * dist x y := by
  obtain ⟨_, _, hc⟩ := hg
  let f := fun y => Real.log |jac (g n) y|
  have hd : Differentiable ℝ (iteratedFDeriv ℝ j f) :=
    (hc n).log_regular.differentiable_iteratedFDeriv (by exact_mod_cast hj)
  have hn (z : E d) : ‖fderiv ℝ (iteratedFDeriv ℝ j f) z‖ ≤ K := by
    rw [norm_fderiv_iteratedFDeriv]
    exact hb n z (j+1) hj
  rw [dist_eq_norm]
  exact (convex_univ (𝕜 := ℝ) (E := E d)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) (fun z _ => hn z) (Set.mem_univ y) (Set.mem_univ x)

private theorem eval_bound (m : (E d) [×d.d]→L[ℝ] ℝ) (l : Ind d) :
    |m (fun j => basis (l j))| ≤ ‖m‖ := by
  rw [← Real.norm_eq_abs]
  simpa [basis] using m.le_opNorm (fun j => basis (l j))

private theorem part_lip {g h : Maps d} (hg : uniformD g) (hh : uniformD h)
    (p : OrderedFinpartition d.d) (hp : p ≠ OrderedFinpartition.atomic d.d) (l : Ind d) :
    lip (fun n x => part p (g n) (h n) x (fun j => basis (l j))) := by
  have hl := length_lt_of_ne_atomic p hp
  obtain ⟨K, hK, hb⟩ := hg.log_bound
  obtain ⟨C, hC, hc⟩ := hh
  have hK0 := zero_le_one.trans hK
  have hC0 := zero_le_one.trans hC
  let F := fun (n : ℕ) (x : E d) =>
    iteratedFDeriv ℝ p.length (fun y => Real.log |jac (g n) y|) (h n x)
  let J := fun (n : ℕ) (x : E d) (i : Fin p.length) =>
    iteratedFDeriv ℝ (p.partSize i) (h n : E d → E d) x
  have boundF (n : ℕ) (x : E d) : ‖F n x‖ ≤ K := hb n _ _ hl.le
  have boundJ (n : ℕ) (x : E d) (i : Fin p.length) : ‖J n x i‖ ≤ C+1 :=
    (hc n).jet_bound _ (p.partSize_pos i) (p.partSize_le i) x
  have boundJs (n : ℕ) (x : E d) : ‖J n x‖ ≤ C+1 :=
    (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ C+1)).mpr (boundJ n x)
  have boundPr (n : ℕ) (x : E d) : ∏ i, ‖J n x i‖ ≤ (C+1)^p.length := by
    exact (Finset.prod_le_prod (fun i _ => norm_nonneg (J n x i))
      (fun i _ => boundJ n x i)).trans_eq (by simp)
  let M := K * (C+1)^p.length
  let L := K * p.length * (C+1)^(p.length - 1) * C + K*(C+1)*(C+1)^p.length
  refine ⟨max 1 (max M L), le_max_left .., ?_, ?_⟩
  · intro n x
    refine (eval_bound _ _).trans ?_
    exact (p.norm_compAlongOrderedFinpartition_le (F n x) (J n x)).trans
      ((mul_le_mul (boundF n x) (boundPr n x) (by positivity) hK0).trans
        ((le_max_left M L).trans (le_max_right ..)))
  · intro n x y
    have h₁ : ‖F n x - F n y‖ ≤ K*(C+1)*dist x y := by
      rw [mul_assoc]
      exact (hg.log_lip hb n _ hl _ _).trans
        (mul_le_mul_of_nonneg_left ((hc n).dist_le x y) hK0)
    have h₂ : ‖J n x - J n y‖ ≤ C * dist x y := by
      apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ C * dist x y)).mpr
      exact fun i => (hc n).jet_lip _ (p.partSize_pos i) (p.partSize_le i) _ _
    have h₃ : max ‖J n x‖ ‖J n y‖ ≤ C+1 := max_le (boundJs n x) (boundJs n y)
    refine (eval_bound (part p (g n) (h n) x - part p (g n) (h n) y) l).trans ?_
    refine (p.norm_compAlongOrderedFinpartition_sub_compAlongOrderedFinpartition_le
      (F n x) (F n y) (J n x) (J n y)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((le_max_right M L).trans (le_max_right ..)) dist_nonneg)
    dsimp only [L]
    rw [add_mul, mul_assoc (K * p.length * _), mul_right_comm (K * (C + 1))]
    exact add_le_add
      (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (boundF n x) (by positivity))
        (pow_le_pow_left₀ (by positivity) h₃ _) (by positivity) (by positivity))
        h₂ (norm_nonneg _) (by positivity))
      (mul_le_mul h₁ (boundPr n y) (by positivity) (by positivity))

private theorem sum_lip {α : Type} (s : Finset α) (u : α → Weight d)
    (h : ∀ i ∈ s, lip (u i)) : lip (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty]
      exact ⟨1, le_rfl, by simp, by simp⟩
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      obtain ⟨A, hA, ha', la⟩ := h a (Finset.mem_insert_self ..)
      obtain ⟨B, hB, hb, lb⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      refine ⟨A + B, hA.trans (le_add_of_nonneg_right (zero_le_one.trans hB)), ?_, ?_⟩
      · intro n x
        exact (abs_add_le ..).trans (add_le_add (ha' n x) (hb n x))
      · intro n x y
        simp only [Pi.add_apply]
        rw [add_sub_add_comm, add_mul]
        exact (abs_add_le ..).trans (add_le_add (la n x y) (lb n x y))

/-- In the order-d logarithmic Jacobian rule, the lower chain-rule terms
form a uniformly bounded Lipschitz weight. -/
theorem uniformD.form_chain {g h : Maps d} (hg : uniformD g) (hh : uniformD h) (l : Ind d) :
    lip (fun n x => form ((g*h) n) x l - form (h n) x l -
      iteratedFDeriv ℝ d.d (fun y => Real.log |jac (g n) y|) (h n x)
        (fun j => fderiv ℝ (h n : E d → E d) x (basis (l j)))) := by
  classical
  let s := Finset.univ.erase (OrderedFinpartition.atomic d.d)
  let U : OrderedFinpartition d.d → Weight d :=
    fun p n x => part p (g n) (h n) x (fun j => basis (l j))
  have hsum : lip (∑ p ∈ s, U p) :=
    sum_lip s U (fun p hp => part_lip hg hh p (Finset.mem_erase.mp hp).1 l)
  convert hsum using 1
  obtain ⟨_, _, c₁⟩ := hg
  obtain ⟨_, _, c₂⟩ := hh
  funext n x
  simp only [Finset.sum_apply, form, Pi.mul_apply, logJac_mul (c₁ n) (c₂ n)]
  have hb : ContDiff ℝ d.d (h n : E d → E d) :=
    Critical.Calculus.lower (c₂ n).1.regular (Nat.le_succ _)
  have hf := (c₁ n).log_regular
  have hh' := (c₂ n).log_regular
  rw [iteratedFDeriv_add (hf.comp hb) hh', Pi.add_apply, add_apply,
    add_sub_cancel_right, iteratedFDeriv_comp (hf.contDiffAt) (hb.contDiffAt) le_rfl,
    FormalMultilinearSeries.taylorComp, sum_apply,
    ← atomic_eval]
  change (∑ p, U p n x) - U (OrderedFinpartition.atomic d.d) n x = ∑ p ∈ s, U p n x
  exact sub_eq_of_eq_add (Finset.sum_erase_add Finset.univ (fun p => U p n x)
    (Finset.mem_univ (OrderedFinpartition.atomic d.d))).symm

end Peak
