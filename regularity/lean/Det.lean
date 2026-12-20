import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Excluding positive determinant weights by evaluation

Fix a family of fewer covectors than the dimension of a vector space. A
rank-one projection into their common kernel acts by zero on these covectors.
Adding the identity gives an invertible map of determinant two which fixes
them. Both the Lie algebra and the group obstruction follow by splitting
every vector argument of a multilinear map into the two eigenspaces.
-/

namespace HaefligerThurston.Determinant
open Module

variable {K V W I J : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Fintype I] [Fintype J]

/-- The rank, trace and determinant facts concern the very same projection. -/
theorem common_kernel_projection [FiniteDimensional K V]
    (hd : Fintype.card J < finrank K V) (x : J → Dual K V) :
    ∃ P : V →ₗ[K] V, (∀ v, P (P v) = P v) ∧
      (∀ j, (x j).comp P = 0) ∧ finrank K (LinearMap.range P) = 1 ∧
      LinearMap.trace K V P = 1 ∧ LinearMap.det (LinearMap.id + P) = 2 := by
  let L : V →ₗ[K] (J → K) := LinearMap.pi x
  have hk : LinearMap.ker L ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rwa [finrank_pi])
  obtain ⟨u, hu, hne⟩ := (LinearMap.ker L).ne_bot_iff.mp hk
  obtain ⟨f, hf⟩ := Projective.exists_dual_eq_one K hne
  have hx (j : J) : x j u = 0 := congrFun (LinearMap.mem_ker.mp hu) j
  refine ⟨f.smulRight u, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    simp [LinearMap.smulRight_apply, hf]
  · intro j
    ext v
    simp [hx]
  · have hr : LinearMap.range (f.smulRight u) = Submodule.span K {u} := by
      ext v
      rw [LinearMap.mem_range, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨f y, rfl⟩
      · rintro ⟨c, rfl⟩
        exact ⟨c • u, by simp [LinearMap.smulRight_apply, hf]⟩
    rw [hr, finrank_span_singleton hne]
  · rw [LinearMap.trace_smulRight, hf]
  · change LinearMap.det (LinearMap.transvection f u) = 2
    rw [LinearMap.transvection.det, hf, one_add_one_eq_two]

/-- A multilinear map is determined by tuples in which each entry lies
in either the image or the kernel of the projection. -/
theorem zero_of_projection_tuples [DecidableEq I]
    (F : MultilinearMap K (fun _ : I => V) W)
    (P : V →ₗ[K] V) (hp : ∀ v, P (P v) = P v)
    (h : ∀ (s : Finset I) (w : I → V),
      (∀ i, P (w i) = if i ∈ s then w i else 0) → F w = 0) :
    F = 0 := by
  ext v
  let u : I → V := fun i => P (v i)
  have hv : u + (v - u) = v := add_sub_cancel _ _
  rw [← hv, F.map_add_univ, zero_apply]
  apply Finset.sum_eq_zero
  intro s _
  apply h s
  intro i
  by_cases hi : i ∈ s <;> simp [hi, u, hp]

variable [CharZero K] {a : ℕ} {c : K}

/-- The determinant factor gives a strictly positive total exponent even
when all vector slots lie in the kernel, including the empty tensor. -/
theorem zero_of_dilation (ha : 0 < a)
    (F : MultilinearMap K (fun _ : I => V) W)
    (P : V →ₗ[K] V) (hp : ∀ v, P (P v) = P v)
    (h : ∀ w : I → V, (2 : K) ^ a • F (fun i => w i + P (w i)) = F w) :
    F = 0 := by
  classical
  apply zero_of_projection_tuples F P hp
  intro s w hw
  have hscale : (fun i => w i + P (w i)) =
      s.piecewise (fun i => (2 : K) • w i) w := by
    funext i
    by_cases hi : i ∈ s <;> simp [hw, hi, two_smul]
  have he := h w
  rw [hscale, F.map_piecewise_smul (fun _ => (2 : K)) w s,
    Finset.prod_const, smul_smul, ← pow_add] at he
  have hn : (2 : K) ^ (a + s.card) ≠ 1 := by
    exact_mod_cast (Nat.one_lt_two_pow (n := a + s.card) (by omega)).ne'
  have hz : ((2 : K) ^ (a + s.card) - 1) • F w = 0 := by
    rw [sub_smul, he, one_smul, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn)

omit [CharZero K] in
/-- Ordered fields include the arbitrary positive rational and real weights. -/
theorem shifts_ne_zero_of_pos [LinearOrder K] [IsStrictOrderedRing K]
    (hc : 0 < c) (n : ℕ) : c + n ≠ 0 :=
  (add_pos_of_pos_of_nonneg hc (Nat.cast_nonneg n)).ne'

/-- Nonintegral positive rational weights over any characteristic-zero field. -/
theorem shifts_ne_zero_of_ratio {d : ℕ} (ha : 0 < a) (hd : 0 < d) (n : ℕ) :
    (a : K) / d + n ≠ 0 := by
  have hd' : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [div_add' _ _ _ hd', ← Nat.cast_mul, ← Nat.cast_add]
  exact div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hd'

omit [CharZero K] in
/-- Lie algebra version. On a tuple having precisely the slots in s
in the image, the source action is multiplication by c + card s. -/
theorem zero_of_infinitesimal_dilation [DecidableEq I] (hc : ∀ n : ℕ, c + n ≠ 0)
    (F : MultilinearMap K (fun _ : I => V) W)
    (P : V →ₗ[K] V) (hp : ∀ v, P (P v) = P v)
    (h : ∀ w : I → V, c • F w +
      ∑ i, F (Function.update w i (P (w i))) = 0) :
    F = 0 := by
  apply zero_of_projection_tuples F P hp
  intro s w hw
  have hslot (i : I) :
      F (Function.update w i (P (w i))) = if i ∈ s then F w else 0 := by
    by_cases hi : i ∈ s <;> simp [hw, hi]
  have he := h w
  simp only [hslot] at he
  rw [Finset.sum_ite_mem _ _ (fun _ => F w), Finset.univ_inter,
    Finset.sum_const, ← Nat.cast_smul_eq_nsmul K, ← add_smul] at he
  exact (smul_eq_zero.mp he).resolve_left (hc s.card)

variable [FiniteDimensional K V]

/-- Pointwise obstruction. Only the stabilizer of this tuple of covectors
is needed, so the target can be an arbitrary inert vector space. -/
theorem zero_of_gl_stabilizer
    (hd : Fintype.card J < finrank K V) (ha : 0 < a) (x : J → Dual K V)
    (F : MultilinearMap K (fun _ : I => V) W)
    (h : ∀ g : V ≃ₗ[K] V, (∀ j, (x j).comp g.toLinearMap = x j) →
      ∀ v : I → V, (LinearMap.det g.toLinearMap) ^ a • F (fun i => g (v i)) = F v) :
    F = 0 := by
  obtain ⟨P, hp, hx, _, _, hdil⟩ := common_kernel_projection hd x
  let D : V →ₗ[K] V := LinearMap.id + P
  have hu : IsUnit D.det := isUnit_iff_ne_zero.mpr (by rw [show D.det = 2 from hdil]; exact two_ne_zero)
  let g := LinearMap.equivOfIsUnitDet hu
  have hg : g.toLinearMap = LinearMap.id + P := LinearMap.coe_equivOfIsUnitDet hu
  have hfix (j : J) : (x j).comp g.toLinearMap = x j := by
    rw [hg, LinearMap.comp_add, hx, add_zero, LinearMap.comp_id]
  apply zero_of_dilation ha F P hp
  intro v
  have he := h g hfix v
  change LinearMap.det g.toLinearMap ^ a • F (fun i => g.toLinearMap (v i)) = F v at he
  rw [hg, hdil] at he
  exact he

/-- No nonzero GL intertwiner from det^a times a tensor power of V to
functions on J covectors. The determinant line has been trivialized,
and the tensor power is represented by multilinear maps. -/
theorem zero_of_gl_covariance
    (hd : Fintype.card J < finrank K V) (ha : 0 < a)
    (F : MultilinearMap K (fun _ : I => V) ((J → Dual K V) → W))
    (h : ∀ (g : V ≃ₗ[K] V) (v : I → V) (x : J → Dual K V),
      (LinearMap.det g.toLinearMap) ^ a • F (fun i => g (v i)) x =
        F v (fun j => (x j).comp g.toLinearMap)) :
    F = 0 := by
  ext v x
  let ev : ((J → Dual K V) → W) →ₗ[K] W := LinearMap.proj x
  have he : ev.compMultilinearMap F = 0 := by
    apply zero_of_gl_stabilizer hd ha x
    intro g hg w
    have hw := h g w x
    rw [funext hg] at hw
    exact hw
  exact congrArg (fun f : MultilinearMap K (fun _ : I => V) W => f v) he

omit [CharZero K] in
/-- Infinitesimal version at one evaluation point. The Lie algebra
stabilizer acts by zero on the evaluated target. -/
theorem zero_of_lie_stabilizer [DecidableEq I]
    (hd : Fintype.card J < finrank K V) (hc : ∀ n : ℕ, c + n ≠ 0) (x : J → Dual K V)
    (F : MultilinearMap K (fun _ : I => V) W)
    (h : ∀ T : V →ₗ[K] V, (∀ j, (x j).comp T = 0) →
      ∀ v : I → V, (c * LinearMap.trace K V T) • F v +
        ∑ i, F (Function.update v i (T (v i))) = 0) :
    F = 0 := by
  obtain ⟨P, hp, hx, _, ht, _⟩ := common_kernel_projection hd x
  apply zero_of_infinitesimal_dilation hc F P hp
  intro v
  simpa only [ht, mul_one] using h P hx v

omit [CharZero K] in
/-- Infinitesimal obstruction for functions of the covectors, given the
evaluation law just for endomorphisms killed by those covectors. -/
theorem zero_of_lie_covariance [DecidableEq I]
    (hd : Fintype.card J < finrank K V) (hc : ∀ n : ℕ, c + n ≠ 0)
    (F : MultilinearMap K (fun _ : I => V) ((J → Dual K V) → W))
    (h : ∀ (T : V →ₗ[K] V) (x : J → Dual K V), (∀ j, (x j).comp T = 0) →
      ∀ v : I → V, (c * LinearMap.trace K V T) • F v x +
        ∑ i, F (Function.update v i (T (v i))) x = 0) :
    F = 0 := by
  ext v x
  let ev : ((J → Dual K V) → W) →ₗ[K] W := LinearMap.proj x
  have he : ev.compMultilinearMap F = 0 :=
    zero_of_lie_stabilizer hd hc x _ (fun T => h T x)
  exact congrArg (fun f : MultilinearMap K (fun _ : I => V) W => f v) he

end HaefligerThurston.Determinant
