import FiniteCritical.OverlapBlocks
import FiniteCritical.OverlapLimit

/-!
# Arbitrary weighted sums on the Whitney grid

Partial sums converge uniformly in every derivative, including on the
boundary of O. The proof uses a net over all finite subsets. No countable
enumeration or summable sequence of single-cube sup norms is needed.
-/

noncomputable section
namespace Critical.Overlap.Grid
open Filter Set Metric FiniteOrderTools.Rapid

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {I : Type*} {r M : ℕ} {K A : ℝ} {E O : Set X}
    {h : X → X} {w : I → ℝ}
variable (P : Grid I O r M K)

def field (h : X → X) (w : I → ℝ) (x : X) :=
  ∑ q ∈ P.active x, w q • P.block q h x

def term (h : X → X) (w : I → ℝ) (j : ℕ) (x : X) (q : I) :=
  w q • iteratedFDeriv ℝ j (P.block q h) x

def jet (h : X → X) (w : I → ℝ) (j : ℕ) (x : X) :=
  ∑ q ∈ P.active x, P.term h w j x q

def sectionSum (h : X → X) (w : I → ℝ) (s : Finset I) (x : X) :=
  ∑ q ∈ s, w q • P.block q h x

lemma term_zero (h : X → X) (w : I → ℝ) (j : ℕ) (x : X) (q : I)
    (hq : q ∉ P.active x) : P.term h w j x q = 0 := by
  rw [term,P.block_zero _ _ _ _ hq,smul_zero]

lemma sectionSum_regular (hh : ContDiff ℝ r h) (w : I → ℝ) (s : Finset I) :
    ContDiff ℝ r (P.sectionSum h w s) :=
  ContDiff.sum fun q _ => (P.block_regular q hh).const_smul (w q)

lemma sectionSum_jet (hh : ContDiff ℝ r h) (w : I → ℝ) (s : Finset I)
    {j : ℕ} (hj : j ≤ r) (x : X) :
    iteratedFDeriv ℝ j (P.sectionSum h w s) x = ∑ q ∈ s, P.term h w j x q := by
  have hr (q) : ContDiff ℝ j (P.block q h) :=
    (P.block_regular q hh).of_le (by exact_mod_cast hj)
  change iteratedFDeriv ℝ j (fun y => ∑ q ∈ s, (w q • P.block q h) y) x = _
  rw [iteratedFDeriv_fun_sum_apply (f := fun q => w q • P.block q h)
    (fun q _ => ((hr q).const_smul (w q)).contDiffAt)]
  exact Finset.sum_congr rfl fun q _ => iteratedFDeriv_const_smul_apply (hr q).contDiffAt

lemma jet_zero (h : X → X) (w : I → ℝ) : iteratedFDeriv ℝ 0 (P.field h w) = P.jet h w 0 := by
  funext x
  unfold jet term
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, field, map_sum, map_smul]

lemma jet_remainder (hh : ContDiff ℝ r h) (w : I → ℝ) (s : Finset I)
    {j : ℕ} (hj : j ≤ r) (x : X) [DecidableEq I] :
    P.jet h w j x - iteratedFDeriv ℝ j (P.sectionSum h w s) x =
      ∑ q ∈ P.active x \ s, P.term h w j x q := by
  rw [P.sectionSum_jet hh w s hj x, jet]
  have he : ∑ q ∈ P.active x ∩ s, P.term h w j x q = ∑ q ∈ s, P.term h w j x q := by
    apply Finset.sum_subset Finset.inter_subset_right
    intro q hq hn
    exact P.term_zero _ _ _ _ _ (fun ha => hn (Finset.mem_inter.mpr ⟨ha,hq⟩))
  rw [← he,sub_eq_iff_eq_add]
  have eq : P.active x \ (P.active x ∩ s) = P.active x \ s := by
    ext q
    simp
  rw [← eq, Finset.sum_sdiff Finset.inter_subset_left]

lemma uniform_jets (he : E ⊆ O) (ho : Oᶜ.Nonempty) (hh : Flat E h r A)
    (hw : ∀ q, |w q| ≤ 1) (j : ℕ) (hj : j ≤ r) :
    TendstoUniformly (fun s => iteratedFDeriv ℝ j (P.sectionSum h w s)) (P.jet h w j) atTop := by
  classical
  refine Metric.tendstoUniformly_iff.mpr ?_
  intro ε hε
  let η := ε / ((M:ℝ)+1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨s,hs⟩ := P.block_tail he ho hh hη
  filter_upwards [Filter.eventually_ge_atTop s] with t ht x
  rw [dist_eq_norm, P.jet_remainder hh.regular w t hj x]
  refine lt_of_le_of_lt (norm_sum_le ..) ?_
  have hp : (P.active x \ t).card ≤ M := (Finset.card_le_card Finset.sdiff_subset).trans (P.count x)
  have htiny (q) (hq : q ∈ P.active x \ t) : ‖P.term h w j x q‖ ≤ η := by
    have hq' : q ∉ s := fun b => (Finset.mem_sdiff.mp hq).2 (ht b)
    rw [term, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw q)).trans (hs q hq' x j hj)
  refine lt_of_le_of_lt (Finset.sum_le_card_nsmul _ _ _ htiny) ?_
  rw [nsmul_eq_mul]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp) hη.le)
  have hε' : ((M:ℝ)+1) * η = ε := mul_div_cancel₀ _ (by positivity)
  linarith only [hε', hη]

theorem field_regular_jet (he : E ⊆ O) (ho : Oᶜ.Nonempty) (hh : Flat E h r A)
    (hw : ∀ q, |w q| ≤ 1) :
    ContDiff ℝ r (P.field h w) ∧ ∀ j ≤ r, iteratedFDeriv ℝ j (P.field h w) = P.jet h w j :=
  jet_limit (P.jet h w) (P.jet_zero h w) (P.sectionSum_regular hh.regular w)
    (P.uniform_jets he ho hh hw)

theorem field_regular (he : E ⊆ O) (ho : Oᶜ.Nonempty) (hh : Flat E h r A)
    (hw : ∀ q, 0 ≤ w q ∧ w q ≤ 1) : ContDiff ℝ r (P.field h w) :=
  (P.field_regular_jet he ho hh
    (fun q => (abs_of_nonneg (hw q).1).le.trans (hw q).2)).1

/-- This pointwise estimate keeps the sum of the weights seen by x.
No overlap bound is lost in the constant. -/
theorem field_at (he : E ⊆ O) (ho : Oᶜ.Nonempty) (hh : Flat E h r A)
    (hw : ∀ q, 0 ≤ w q ∧ w q ≤ 1) (x : X) :
    At (P.field h w) r x (jetCost r K * A * ∑ q ∈ P.active x, w q) := by
  have b := P.field_regular_jet he ho hh
    (fun q => (abs_of_nonneg (hw q).1).le.trans (hw q).2)
  intro j hj
  rw [b.2 j hj, jet, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [term, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw q).1, mul_comm]
  exact mul_le_mul_of_nonneg_right (P.block_size he ho hh q x j hj) (hw q).1

theorem field_size (he : E ⊆ O) (ho : Oᶜ.Nonempty) (hh : Flat E h r A)
    (hw : ∀ q, 0 ≤ w q ∧ w q ≤ 1) : Size (P.field h w) r (jetCost r K * A * M) := by
  intro x
  apply (P.field_at he ho hh hw x).mono le_rfl
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg
    (jetCost_pos r (zero_lt_one.trans_le P.constant)).le hh.nonneg)
  have hc := Finset.sum_le_card_nsmul (P.active x) w 1 (fun q _ => (hw q).2)
  rw [nsmul_eq_mul,mul_one] at hc
  exact hc.trans (Nat.cast_le.mpr (P.count x))

lemma field_value (h : X → X) (w : I → ℝ) (x : X) :
    P.field h w x = (∑ q ∈ P.active x, w q * P.ρ q x) • h x := by
  simp only [field, block, Finset.sum_smul, mul_smul]

lemma field_zero (h : X → X) : P.field h (fun _ => 0) = 0 := by
  funext x
  simp [field]

lemma field_add (h : X → X) (u w : I → ℝ) :
    P.field h (fun q => u q + w q) = P.field h u + P.field h w := by
  funext x
  simp only [field, add_smul, Finset.sum_add_distrib, Pi.add_apply]

lemma field_one (he : E ⊆ O) (hh : Flat E h r A) : P.field h (fun _ => 1) = h := by
  funext x
  rw [P.field_value]
  by_cases hx : x ∈ O
  · simp only [one_mul,P.unity _ hx,one_smul]
  have hzero : h x = 0 := by
    apply norm_eq_zero.mp
    rw [← norm_iteratedFDeriv_zero (𝕜:=ℝ), hh.outside x (fun h' => hx (he h')) 0 (Nat.zero_le _)]
    exact norm_zero
  simp only [hzero,smul_zero]

lemma field_le (h : X → X) (hw : ∀ q, 0 ≤ w q ∧ w q ≤ 1) (x : X) :
    ‖P.field h w x‖ ≤ ‖h x‖ := by
  by_cases hx : x ∈ O
  · have hn : 0 ≤ ∑ q ∈ P.active x, w q * P.ρ q x :=
      Finset.sum_nonneg fun q _ => mul_nonneg (hw q).1 (P.nonneg q x)
    have hl : ∑ q ∈ P.active x, w q * P.ρ q x ≤ 1 :=
      (Finset.sum_le_sum (s:=P.active x) (fun q _ =>
        mul_le_of_le_one_left (P.nonneg q x) (hw q).2)).trans (P.unity x hx).le
    rw [P.field_value,norm_smul,Real.norm_eq_abs,abs_of_nonneg hn]
    exact mul_le_of_le_one_left (norm_nonneg _) hl
  have ha : P.active x = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    exact hx (P.inside q ((P.membership x q).mp hq))
  rw [P.field_value,ha,Finset.sum_empty,zero_smul,norm_zero]
  exact norm_nonneg _

lemma field_depth (hh : Flat E h r A) (hw : ∀ q, 0 ≤ w q ∧ w q ≤ 1) (x : X) :
    ‖P.field h w x‖ ≤ A * depth E x ^ r := by
  apply (P.field_le h hw x).trans
  simpa only [norm_iteratedFDeriv_zero, Nat.sub_zero] using hh.jet x 0 (Nat.zero_le _)

end Critical.Overlap.Grid
