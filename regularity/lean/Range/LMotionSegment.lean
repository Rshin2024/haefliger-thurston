import Range.GBase
import FiniteCritical.ComponentSubdivision

/-!
# Subdividing the based rays in a parameter simplex

One uniform mesh works on the whole closed simplex. All partial products
fix the complement of the same prescribed compact subset of the target.
-/
noncomputable section
namespace HTRange.Local

open FiniteTransport Critical.Component Critical.Shift Equiv Set Metric
open scoped unitInterval

variable {k n r : ℕ} {U V D : Set (E n)}

/-- Parameter at time s on the affine ray ending at t. -/
def ray (s : I) (t : Δ k) : Δ k :=
  ⟨(1-s.val) • (origin k).val + s.val • t.val,
    convex_stdSimplex ℝ _ (origin k).property t.property
      (sub_nonneg.mpr s.property.2) s.property.1 (sub_add_cancel _ _)⟩

theorem ray_zero (t : Δ k) : ray 0 t = origin k := by
  apply Subtype.ext
  simp [ray]

theorem ray_one (t : Δ k) : ray 1 t = t := by
  apply Subtype.ext
  simp [ray]

theorem ray_origin (s : I) : ray s (origin k) = origin k := by
  apply Subtype.ext
  simp [ray, ← add_smul]

theorem ray_continuous (k : ℕ) :
    Continuous (fun p : I × Δ k => ray p.1 p.2) := by
  unfold ray
  have h : Continuous (fun p : I × Δ k => p.1.val) := continuous_fst.subtype_val
  exact (((continuous_const.sub h).smul (continuous_const (y := (origin k).val))).add
    (h.smul continuous_snd.subtype_val)).subtype_mk _

theorem ray_fixed_continuous (s : I) : Continuous (ray (k := k) s) :=
  (ray_continuous k).comp ((continuous_const (y := s)).prodMk continuous_id)

theorem ray_grid (k : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∀ j < N, ∀ t : Δ k,
      dist (ray (grid N (j+1)) t) (ray (grid N j) t) < δ := by
  have hu := isCompact_univ.uniformContinuousOn_of_continuous
    (ray_continuous k).continuousOn
  obtain ⟨η,hη,he⟩ := Metric.uniformContinuousOn_iff.mp hu δ hd
  obtain ⟨N,hN⟩ := exists_nat_gt (1/η)
  have hp : 0 < N := by exact_mod_cast (lt_trans (by positivity : 0 < 1/η) hN)
  have hm : 1 / (N : ℝ) < η := (div_lt_iff₀ (by positivity : 0 < (N:ℝ))).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hη).mp hN)
  refine ⟨N,hp,?_⟩
  intro j hj t
  apply he (grid N (j+1),t) (mem_univ _) (grid N j,t) (mem_univ _)
  rw [Prod.dist_eq,dist_self,grid_dist hj]
  exact max_lt hm hη


/-- The input is a single collection of short moves over a common spatial
support. A step can depend on its two continuous parameter maps. -/
def ShortMoves (F : ChartOn r (Δ k) U) (D : Set (E n)) (δ : ℝ) : Prop :=
  ∀ a b : Δ k → Δ k, Continuous a → Continuous b → a (origin k) = b (origin k) →
    (∀ t, dist (b t) (a t) < δ) →
    ∃ p : Δ k → Perm (E n), Family r p ∧ p (origin k) = 1 ∧
      (∀ t, Supported D (p t)) ∧ ∀ t x, x ∈ U → p t (F.f (a t) x) = F.f (b t) x

theorem ShortMoves.assemble {F : ChartOn r (Δ k) U} {δ : ℝ} (h : ShortMoves F D δ)
    (hd : 0 < δ) (hD : IsCompact D) (hDV : D ⊆ V) :
    ∃ A : XObj n r V k, ∀ t x, x ∈ U → A.val.val t (F.f (origin k) x) = F.f t x := by
  obtain ⟨N,hN,hclose⟩ := ray_grid k hd
  have partial_product (j : ℕ) (hj : j ≤ N) :
      ∃ p : Δ k → Perm (E n), Family r p ∧ p (origin k) = 1 ∧
        (∀ t, Supported D (p t)) ∧ ∀ t x, x ∈ U →
          p t (F.f (origin k) x) = F.f (ray (grid N j) t) x := by
    induction j with
    | zero =>
      refine ⟨fun _ => 1, Family.one r, rfl, fun _ => Supported.one _, ?_⟩
      intro t x _
      rw [grid_zero, ray_zero, Perm.one_apply]
    | succ j ih =>
      obtain ⟨p,hp,h₀,hs,he⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨q,hq,hq₀,hqs,hqe⟩ := h (ray (grid N j)) (ray (grid N (j+1)))
        (ray_fixed_continuous _) (ray_fixed_continuous _)
        ((ray_origin _).trans (ray_origin _).symm) (hclose j hj)
      refine ⟨fun t => q t * p t, hq.mul hp, ?_, fun t => (hqs t).mul (hs t), ?_⟩
      · simp only [hq₀, h₀, one_mul]
      · intro t x hx
        rw [Perm.mul_apply, he t x hx, hqe t x hx]
  obtain ⟨p,hp,h₀,hs,he⟩ := partial_product N le_rfl
  refine ⟨⟨⟨p,hp,h₀⟩,D,hD,hDV,hs⟩,?_⟩
  intro t x hx
  exact (he t x hx).trans (by rw [grid_last hN,ray_one])

end HTRange.Local

