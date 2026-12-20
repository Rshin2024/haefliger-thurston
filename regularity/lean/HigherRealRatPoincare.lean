import HigherRealRatDescend

/-!
# Exactness of the polynomial Lie cochain complex

Contract a closed form against a central direction, integrate each
coefficient polynomial in that direction, then subtract the differential
of the result. The residual form descends to one lower dimension.
-/

noncomputable section
namespace HaefligerThurston.RationalCE
open WeightedCE ExteriorAlgebra Hopf

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [FiniteDimensional ℚ L] [FiniteDimensional ℚ M] {ts : Terms} {n : ℕ}

omit [FiniteDimensional ℚ L] in
lemma D_sub {A : Type} [AddCommGroup A] [Module ℚ A]
    (r : L →ₗ[ℚ] A →ₗ[ℚ] A) (f g : Form L A) :
    D r (f-g) = D r f - D r g := map_sub _ _ _

omit [FiniteDimensional ℚ M] in
theorem Fiber.horizontalize (F : Fiber L M) (ts : Terms) (f : Form L (P L)) :
    ∃ b : Form L (P L), iop F.x (f - D (ρ ts) b) = 0 := by
  obtain ⟨a,ha⟩ := (ρ ts F.x).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (central_surjective ts F.nz F.central))
  let b := a.comp (iop F.x f)
  have hb : iop F.x b = 0 := by
    change a.comp (iop F.x (iop F.x f)) = _
    rw [iop_sq,LinearMap.comp_zero]
  have he : adj (ρ ts) F.x b = iop F.x f := by
    apply LinearMap.ext
    intro z
    rw [F.adj_central]
    exact DFunLike.congr_fun ha (iop F.x f z)
  refine ⟨b,?_⟩
  have hi : iop F.x (f - D (ρ ts) b) = iop F.x f - iop F.x (D (ρ ts) b) := rfl
  rw [hi,D_insert,hb,map_zero,he]
  apply LinearMap.ext
  intro z; simp only [LinearMap.sub_apply,LinearMap.zero_apply,sub_zero,sub_self]

theorem exact_full (ht : Normalized ts) [LieRing.IsNilpotent L]
    (ha : AssociativeOn ts L) (f : Form L (P L)) (hc : D (ρ ts) f = 0)
    (hf : f 1 = 0) : ∃ b, D (ρ ts) b = f := by
  revert ha f
  apply fiber_induction (Q := fun L _ _ _ => AssociativeOn ts L →
    ∀ f : Form L (P L), D (ρ ts) f = 0 → f 1 = 0 → ∃ b, D (ρ ts) b = f) _ _ L
  · intro V _ _ _ _ _ g _ hg
    refine ⟨0,?_⟩
    rw [map_zero]
    apply LinearMap.ext
    intro z
    induction z using CliffordAlgebra.left_induction with
    | algebraMap c => rw [Algebra.algebraMap_eq_smul_one,map_smul,map_smul,hg,
        LinearMap.zero_apply]
    | add a b i j => rw [map_add,map_add,i,j]
    | ι_mul z x _ => rw [Subsingleton.elim x 0,map_zero,zero_mul,map_zero,map_zero]
  · intro V W _ _ _ _ _ _ F ih ha f hc hf
    obtain ⟨b,hb⟩ := F.horizontalize ts f
    let g := f - D (ρ ts) b
    have hg : D (ρ ts) g = 0 := by
      unfold g
      rw [D_sub,hc,D_sq (acts ht ha)]
      apply LinearMap.ext
      intro z
      rw [LinearMap.sub_apply,sub_self];rfl
    have he : F.down g 1 = 0 := by
      unfold Fiber.down
      rw [carry_apply,outer_one]
      unfold g
      rw [LinearMap.sub_apply,hf,D_one,sub_zero,map_zero]
    obtain ⟨c,dc⟩ := ih (F.assoc ha) (F.down g) (F.D_down g hb hg) he
    refine ⟨F.up c + b,?_⟩
    rw [map_add,F.D_up,dc,F.up_down g hb hg]
    apply LinearMap.ext
    intro z
    unfold g
    rw [LinearMap.add_apply,LinearMap.sub_apply,sub_add_cancel]

theorem exact_form (ht : Normalized ts) [LieRing.IsNilpotent L]
    (ha : AssociativeOn ts L) {f : Form L (P L)} (hf : Only (n+1) f)
    (hc : D (ρ ts) f = 0) : ∃ b, Only n b ∧ D (ρ ts) b = f := by
  obtain ⟨b,rfl⟩ := exact_full ht ha f hc (hf 0 (by omega) 1 unit_mem)
  exact ⟨_,only_grade b n,D_grade _ hf⟩

lemma constant_of_ρ {f : P L} (hf : ∀ x, ρ ts x f = 0) (x : L) : f.val x = f.val 0 := by
  have h : ∀ a : ℚ, coeff 1 (fun t : ℚ => f.val ((t+a) • x)) = 0 := by
    intro a
    have he (t : ℚ) : law ts (a • x) (t • x) = (t+a) • x := by
      rw [law_add (by rw [smul_lie,lie_smul,lie_self,smul_zero,smul_zero]),add_smul,add_comm]
    have hy := congrArg (fun g : P L => g.val (a • x)) (hf x)
    change (ρ ts x f).val (a • x) = 0 at hy
    simpa only [ρ_apply,he] using hy
  simpa using derivative_constant ((regular f).comp (line_poly x)) h 1

lemma constant_at_one {f : Form L (P L)} (hc : D (ρ ts) f = 0) (x : L) :
    (f 1).val x = (f 1).val 0 := by
  apply constant_of_ρ (ts:=ts)
  intro y
  have h := D_cons (ρ ts) f y 1
  rw [hc,LinearMap.zero_apply,D_one,adj_apply,WeightedCE.act_one,map_zero,sub_zero,
    sub_zero] at h
  exact h.symm

end HaefligerThurston.RationalCE
