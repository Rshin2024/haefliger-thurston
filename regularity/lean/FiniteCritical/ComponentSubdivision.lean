import FiniteCritical.ComponentPaths

/-!
# Exact subdivision in the based path group

The prefix at time s is t ↦ p(s t). Consecutive prefix ratios multiply
to the original path, as an equality before taking homotopy classes.
Their endpoints are the usual subdivision increments.
-/

noncomputable section
namespace Critical.Component

open Equiv Metric Set Filter Topology
open scoped unitInterval
open Critical.Shift FiniteOrderTools.Rapid

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {R ε : ℝ} {r : ℕ}

theorem ratio_family (p : Paths E r) :
    Family r (fun x : I × I => p.val x.1 * (p.val x.2)⁻¹) :=
  ((family p).precomp continuous_fst).mul ((family p).precomp continuous_snd).inv

theorem ratio_jet (p : Paths E r) (hR : ∀ t, Supported (closedBall (0:E) R) (p.val t))
    (k : ℕ) (hk : k ≤ r) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : I, dist s t < δ →
      ∀ x, ‖iteratedFDeriv ℝ k (((p.val s * (p.val t)⁻¹ : Perm E) : E → E) - id) x‖ ≤ ε := by
  let u := fun w : I × I => ((p.val w.1 * (p.val w.2)⁻¹ : Perm E) : E → E) - id
  let j := fun v : (I × I) × E => ‖iteratedFDeriv ℝ k (u v.1) v.2‖
  have hj : Continuous j := ((ratio_family p).displacement.joint k hk).norm
  have hu := (isCompact_univ.prod (isCompact_closedBall (0:E) R)).uniformContinuousOn_of_continuous
    hj.continuousOn
  obtain ⟨δ,hδ,e⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  refine ⟨δ,hδ,?_⟩
  intro s t hst x
  by_cases hx : x ∈ closedBall (0:E) R
  · have hd : dist ((s,t),x) ((t,t),x) < δ := by
      simp only [Prod.dist_eq,dist_self,max_lt_iff]
      exact ⟨⟨hst,hδ⟩,hδ⟩
    have hz : j ((t,t),x) = 0 := by
      change ‖iteratedFDeriv ℝ k (((p.val t * (p.val t)⁻¹ : Perm E) : E → E) - id) x‖ = 0
      rw [mul_inv_cancel]
      exact norm_le_zero_iff.mp ((Small.one k R (E:=E)).size x k le_rfl) ▸ by simp
    have g := e ((s,t),x) ⟨mem_univ _,hx⟩ ((t,t),x) ⟨mem_univ _,hx⟩ hd
    rw [hz,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ j ((s,t),x)
      from norm_nonneg _)] at g
    exact g.le
  have hs := (hR s).mul (hR t).inv
  have hoff : u (s,t) =ᶠ[𝓝 x] 0 := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
    change (p.val s * (p.val t)⁻¹ : Perm E) y - y = 0
    rw [hs y hy,sub_self]
  exact (vanished hoff k k le_rfl).trans he.le

theorem close_ratio (p : Paths E r) (hR : ∀ t, Supported (closedBall (0:E) R) (p.val t))
    (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : I, dist s t < δ → Small r R ε (p.val s * (p.val t)⁻¹) := by
  choose d hd h using fun k : Fin (r+1) => ratio_jet p hR k.val (Nat.le_of_lt_succ k.isLt) he
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  refine ⟨d i,hd i,?_⟩
  intro s t hst
  have q := ratio_family p
  refine ⟨(hR s).mul (hR t).inv,q.jets.regular (s,t),q.back (s,t),?_⟩
  intro x k hk
  let l : Fin (r+1) := ⟨k,Nat.lt_succ_of_le hk⟩
  exact h l s t (hst.trans_le (hi _ (Finset.mem_univ _))) x

def initial (p : Paths E r) (s : I) : Paths E r :=
  ⟨fun t => p.val (s*t), by simp only [mul_zero,start],
    (family p).precomp (continuous_const.mul continuous_id)⟩

@[simp] theorem initial_zero (p : Paths E r) : initial p 0 = 1 := by
  apply Subtype.ext
  funext t
  change p.val (0*t) = 1
  rw [zero_mul,start]

@[simp] theorem initial_one (p : Paths E r) : initial p 1 = p := by
  apply Subtype.ext
  funext t
  change p.val (1*t) = p.val t
  rw [one_mul]

theorem step_dist (s t u : I) : dist (s*u) (t*u) ≤ dist s t := by
  change dist ((s:ℝ)*(u:ℝ)) ((t:ℝ)*(u:ℝ)) ≤ dist (s:ℝ) (t:ℝ)
  rw [dist_eq_norm,dist_eq_norm,← sub_mul,norm_mul,Real.norm_of_nonneg u.property.1]
  exact mul_le_of_le_one_right (norm_nonneg _) u.property.2

def grid (n k : ℕ) : I :=
  ⟨((min k n : ℕ) : ℝ) / n,
    unitInterval.div_mem (by positivity) (by positivity) (by exact_mod_cast min_le_right k n)⟩

@[simp] theorem grid_zero (n : ℕ) : grid n 0 = 0 := by
  apply Subtype.ext
  change ((min 0 n : ℕ) : ℝ) / n = 0
  simp

theorem grid_last {n : ℕ} (hn : 0 < n) : grid n n = 1 := by
  apply Subtype.ext
  change ((min n n : ℕ) : ℝ) / n = 1
  rw [min_self,div_self (by positivity)]

theorem grid_dist {n k : ℕ} (hk : k < n) :
    dist (grid n (k+1)) (grid n k) = 1 / (n:ℝ) := by
  change dist (((min (k+1) n : ℕ) : ℝ) / n) (((min k n : ℕ) : ℝ) / n) = _
  rw [min_eq_left hk,min_eq_left hk.le,Real.dist_eq,← sub_div,Nat.cast_succ,
    add_sub_cancel_left,abs_of_nonneg (by positivity)]

def increment (p : Paths E r) (n k : ℕ) : Paths E r :=
  initial p (grid n (k+1)) * (initial p (grid n k))⁻¹

theorem increment_end (p : Paths E r) (n k : ℕ) :
    (increment p n k).val 1 = p.val (grid n (k+1)) * (p.val (grid n k))⁻¹ := by
  change p.val (grid n (k+1)*1) * (p.val (grid n k*1))⁻¹ = _
  rw [mul_one,mul_one]

theorem increments_prod (p : Paths E r) (n k : ℕ) :
    ((List.range k).reverse.map (increment p n)).prod = initial p (grid n k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.map_cons,List.prod_cons,ih,increment,inv_mul_cancel_right]

/-- Exact subdivision with every intermediate value of each factor small. -/
theorem subdivision (p : Paths E r) (hR : ∀ t, Supported (closedBall (0:E) R) (p.val t))
    (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧
      (∀ k < n, ∀ t, Small r R ε ((increment p n k).val t)) ∧
      ((List.range n).reverse.map (increment p n)).prod = p := by
  obtain ⟨δ,hδ,h⟩ := close_ratio p hR he
  obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
  have hn' : 0 < n := by exact_mod_cast (lt_trans (by positivity : 0 < 1/δ) hn)
  have he' : 1 / (n:ℝ) < δ := (div_lt_iff₀ (by positivity : (0:ℝ) < n)).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hn)
  refine ⟨n,hn',?_,by rw [increments_prod,grid_last hn',initial_one]⟩
  intro k hk t
  exact h _ _ ((step_dist (grid n (k+1)) (grid n k) t).trans_lt
    ((grid_dist hk).trans_lt he'))

end Critical.Component
