import CloseLaw

/-!
# The small integral two-cycle theorem in every dimension at least two

The dimension is dim+2. Both chain maps are the actual inhomogeneous
integral bar differentials. The order m and tolerance for the input
cycle are uniform over all finite lengths and integer multiplicities.
Every triple used by the filling has the specified C¹ bound.
-/
noncomputable section
namespace HaefligerThurston.CloseBar
open Rapid Filter Metric Set Finsupp groupHomology
open HaefligerThurston.Local.Integral (trivialRep)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {ε : ℝ}

lemma boundary_of_local (hp : 0 < ε) (f : Diff E → Coeff ε E)
    (v : Two E) (hv : d₂₁ (trivialRep (Diff E)) v = 0)
    (h : ∀ p ∈ v.support, Rapid.gauge p.1 1 ≤ ε ∧ Rapid.gauge p.2 1 ≤ ε ∧
        f (p.1*p.2) = f p.1 + f p.2 + defect ε p.1 p.2) :
    v ∈ boundary ε E := by
  have hz : (d₂₁ (trivialRep (Diff E))).hom v = 0 := hv
  have e : test ε f v = 0 := by
    have eq : v = ∑ i ∈ v.support, single i (v i) := v.sum_single.symm
    rw [eq,map_sum]
    apply Finset.sum_eq_zero
    rintro ⟨x,y⟩ hxy
    have hs : single (x,y) (v (x,y)) = v (x,y) • single (x,y) (1:ℤ) := by
      rw [smul_single,smul_eq_mul,mul_one]
    obtain ⟨a,b,e⟩ := h _ hxy
    rw [hs,map_smul,test_generator hp f a b e,smul_zero]
  rw [test,LinearMap.add_apply,LinearMap.comp_apply,hz,map_zero,add_zero] at e
  exact (Submodule.Quotient.mk_eq_zero (boundary ε E)).mp e

/-- The bound on the three output entries may be chosen before the
input support and the chain. Output support is compact since the chain
is finite. -/
theorem fill (dim : ℕ) (b : ℕ) {ε : ℝ} (hp : 0 < ε) :
    ∃ m, ∀ v : Two (DimSpace dim), d₂₁ (Rep.trivial ℤ (DimGroup dim) ℤ) v = 0 →
      (∀ p ∈ v.support, p.1 ∈ (Rapid.scale (DimSpace dim)).U b m ∧
        p.2 ∈ (Rapid.scale (DimSpace dim)).U b m) →
      ∃ w : Three (DimSpace dim), d₃₂ (Rep.trivial ℤ (DimGroup dim) ℤ) w = v ∧
        ∀ p ∈ w.support, Rapid.gauge p.1 1 ≤ ε ∧ Rapid.gauge p.2.1 1 ≤ ε ∧
          Rapid.gauge p.2.2 1 ≤ ε := by
  obtain ⟨f,h⟩ := Dimension.primitive (dim:=dim) (law hp)
  obtain ⟨n,hn⟩ := h b
  obtain ⟨m,hm⟩ := Nearby.small_uniform (E:=DimSpace dim) hp b
  refine ⟨max n m, fun v hv u => ?_⟩
  have v₁ (x : DimGroup dim) (i : ℕ) (hi : i ≤ max n m)
      (hx : x ∈ (Rapid.scale (DimSpace dim)).U b (max n m)) :
      x ∈ (Rapid.scale (DimSpace dim)).U b i :=
    ⟨hx.1,hx.2.1.mono hi (tol_anti hi),hx.2.2.mono hi (tol_anti hi)⟩
  have he : v ∈ boundary ε (DimSpace dim) := by
    apply boundary_of_local hp f v hv
    intro p e
    obtain ⟨x,y⟩ := u p e
    exact ⟨hm _ (v₁ _ _ (le_max_right ..) x),hm _ (v₁ _ _ (le_max_right ..) y),
      hn _ (v₁ _ _ (le_max_left ..) x) _ (v₁ _ _ (le_max_left ..) y)⟩
  obtain ⟨w,hw,hv⟩ := he
  exact ⟨w,hv,fun _ e => hw e⟩

end HaefligerThurston.CloseBar
