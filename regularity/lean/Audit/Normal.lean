import Uniform.Question

/-!
# Direct checks on the chart order, derivative and normal map

The only project import is the statement. All continuity arguments use
the quotient and subspace topologies of that statement.
-/

noncomputable section
namespace RegularityProfile.Audit
open scoped Topology ContDiff

section Orders

theorem degree_lt_analytic (s : Regularity) : @degree s < ω :=
  WithTop.coe_lt_top _

theorem smooth_degree : @degree smooth = ∞ := rfl

theorem finite_degree (d : ℕ) : @degree (finite d) = (d+1 : ℕ) := by
  rw [← WithTop.coe_natCast]
  rfl

theorem smooth_chart (n : ℕ) :
    @Chart smooth n = {f : OpenPartialHomeomorph (E n) (E n) //
      ContDiffOn ℝ ∞ f f.source ∧ ContDiffOn ℝ ∞ f.symm f.target} := rfl

theorem finite_chart (d n : ℕ) :
    @Chart (finite d) n = {f : OpenPartialHomeomorph (E n) (E n) //
      ContDiffOn ℝ (d+1 : ℕ) f f.source ∧ ContDiffOn ℝ (d+1 : ℕ) f.symm f.target} := by
  unfold Chart
  rw [finite_degree]

/-- Smoothness of both directions is equivalent to having every
positive finite order on the same two open sets. -/
theorem smooth_chart_iff_all_finite {n : ℕ} (f : OpenPartialHomeomorph (E n) (E n)) :
    (ContDiffOn ℝ (@degree smooth) f f.source ∧
      ContDiffOn ℝ (@degree smooth) f.symm f.target) ↔
      ∀ d : ℕ, ContDiffOn ℝ (@degree (finite d)) f f.source ∧
        ContDiffOn ℝ (@degree (finite d)) f.symm f.target := by
  simp only [smooth_degree, finite_degree, contDiffOn_infty]
  constructor
  · exact fun h d => ⟨h.1 (d+1),h.2 (d+1)⟩
  · intro h
    exact ⟨fun d => (h d).1.of_le (by exact_mod_cast Nat.le_succ d),
      fun d => (h d).2.of_le (by exact_mod_cast Nat.le_succ d)⟩

end Orders

section Derivative

variable [s : Regularity] {n : ℕ}

/-- At every represented point the actual Fréchet derivative exists. -/
theorem derivative_at_germ (f : Chart n) (x : E n) (h : x ∈ f.val.source) :
    HasFDerivAt f.val (derivative (germ f x h)) x :=
  (f.property.1.differentiableOn (by simp)).hasFDerivAt (f.val.open_source.mem_nhds h)

/-- An inverse defined only locally suffices for the two derivative identities. -/
theorem derivative_germ_inverse (f : Chart n) (x : E n) (hx : x ∈ f.val.source) :
    fderiv ℝ f.val.symm (f.val x) * derivative (germ f x hx) = 1 ∧
    derivative (germ f x hx) * fderiv ℝ f.val.symm (f.val x) = 1 := by
  have hy := f.val.map_source hx
  have hxy := f.val.left_inv hx
  have u := derivative_at_germ f x hx
  have v := (f.property.2.differentiableOn (by simp)).hasFDerivAt
    (f.val.open_target.mem_nhds hy)
  have hl : (f.val.symm ∘ f.val) =ᶠ[𝓝 x] id := by
    filter_upwards [f.val.open_source.mem_nhds hx] with y h
    exact f.val.left_inv h
  have hr : (f.val ∘ f.val.symm) =ᶠ[𝓝 (f.val x)] id := by
    filter_upwards [f.val.open_target.mem_nhds hy] with y h
    exact f.val.right_inv h
  have u' : HasFDerivAt f.val (derivative (germ f x hx)) (f.val.symm (f.val x)) := by
    rw [hxy]
    exact u
  exact ⟨(v.comp x u).fderiv.symm.trans (hl.fderiv_eq.trans fderiv_id),
    (u'.comp (f.val x) v).fderiv.symm.trans (hr.fderiv_eq.trans fderiv_id)⟩

theorem derivative_isUnit (a : Arrow n) : IsUnit (derivative a) := by
  induction a using Quot.ind with
  | mk z =>
    obtain ⟨f,x,h⟩ := z
    obtain ⟨e₁,e₂⟩ := derivative_germ_inverse f x h
    exact ⟨⟨_,_,e₂,e₁⟩,rfl⟩

theorem derivative_continuous (n : ℕ) : Continuous (@derivative s n) := by
  rw [(isQuotientMap_quot_mk (r := @same s n)).continuous_iff]
  apply continuous_sigma_iff.mpr
  intro f
  exact continuousOn_iff_continuous_domRestrict.mp
    (f.property.1.continuousOn_fderiv_of_isOpen f.val.open_source one_le_degree)

/-- The same derivative, now taking values in the actual unit group. -/
def normalDerivativeGL (a : Arrow n) : (Matrix n)ˣ := (derivative_isUnit a).unit

theorem normalDerivativeGL_val (a : Arrow n) :
    (normalDerivativeGL a).val = derivative a := rfl

theorem normalDerivativeGL_inv (f : Chart n) (x : E n) (hx : x ∈ f.val.source) :
    ((normalDerivativeGL (germ f x hx))⁻¹).val = fderiv ℝ f.val.symm (f.val x) := by
  obtain ⟨hl,hr⟩ := derivative_germ_inverse f x hx
  have he : normalDerivativeGL (germ f x hx) =
      (⟨_,_,hr,hl⟩ : (Matrix n)ˣ) := Units.ext rfl
  rw [he]
  rfl

theorem normalDerivativeGL_continuous (n : ℕ) :
    Continuous (@normalDerivativeGL s n) := by
  apply Units.continuous_iff.mpr
  refine ⟨derivative_continuous n, ?_⟩
  rw [(isQuotientMap_quot_mk (r := @same s n)).continuous_iff]
  apply continuous_sigma_iff.mpr
  intro f
  have hc : ContinuousOn (fderiv ℝ f.val.symm ∘ f.val) f.val.source :=
    (f.property.2.continuousOn_fderiv_of_isOpen f.val.open_target one_le_degree).comp
      f.val.continuousOn (fun _ hx => f.val.map_source hx)
  exact (continuousOn_iff_continuous_domRestrict.mp hc).congr
    (fun x => (normalDerivativeGL_inv f x.val x.property).symm)

theorem normalDerivativeGL_identity (x : E n) :
    normalDerivativeGL (identity x) = 1 := Units.ext fderiv_id

theorem normalDerivativeGL_composite {a b c : Arrow n} (h : Composite a b c) :
    normalDerivativeGL c = normalDerivativeGL b * normalDerivativeGL a := by
  obtain ⟨f,g,x,hx,hy,rfl,rfl,rfl⟩ := h
  apply Units.ext
  exact fderiv_comp x (derivative_at_germ g _ hy).differentiableAt
    (derivative_at_germ f _ hx).differentiableAt

end Derivative

section Reindex

variable {k l m : ℕ}

def linearRestrict (n : ℕ) (u : V k → V l) (p : LinearNerve n l) : LinearNerve n k :=
  ⟨fun i j => p.val (u i) (u j), fun _ => p.property.1 _,
    fun _ _ _ => p.property.2 _ _ _⟩

theorem linearRestrict_id (n : ℕ) (p : LinearNerve n k) :
    linearRestrict n id p = p := rfl

theorem linearRestrict_comp (n : ℕ) (u : V k → V l) (v : V l → V m)
    (p : LinearNerve n m) :
    linearRestrict n u (linearRestrict n v p) = linearRestrict n (v ∘ u) p := rfl

theorem linearRestrict_continuous (n : ℕ) (u : V k → V l) :
    Continuous (linearRestrict n u) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply (u j)).comp ((continuous_apply (u i)).comp continuous_subtype_val)

theorem linearFace_continuous (n k : ℕ) (i : V (k+1)) :
    Continuous (linearFace n k i) :=
  linearRestrict_continuous n i.succAbove

variable [s : Regularity]

def germRestrict (n : ℕ) (u : V k → V l) (p : GermNerve n l) : GermNerve n k :=
  ⟨(p.val.1 ∘ u, fun i j => p.val.2 (u i) (u j)), fun _ _ => p.property.1 _ _,
    fun _ => p.property.2.1 _, fun _ _ _ => p.property.2.2 _ _ _⟩

theorem germRestrict_id (n : ℕ) (p : GermNerve n k) : germRestrict n id p = p := rfl

theorem germRestrict_comp (n : ℕ) (u : V k → V l) (v : V l → V m)
    (p : GermNerve n m) :
    germRestrict n u (germRestrict n v p) = germRestrict n (v ∘ u) p := rfl

theorem germRestrict_continuous (n : ℕ) (u : V k → V l) :
    Continuous (germRestrict n u) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · exact continuous_pi fun i => (continuous_apply (u i)).comp continuous_subtype_val.fst
  · exact continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply (u j)).comp ((continuous_apply (u i)).comp continuous_subtype_val.snd)

theorem germFace_continuous (n k : ℕ) (i : V (k+1)) :
    Continuous (germFace n k i) :=
  germRestrict_continuous n i.succAbove

/-- This includes repetitions and arbitrary changes of vertex order. -/
theorem differentiate_restrict (n : ℕ) (u : V k → V l) (p : GermNerve n l) :
    differentiate (germRestrict n u p) = linearRestrict n u (differentiate p) := rfl

theorem differentiate_face (n k : ℕ) (i : V (k+1)) (p : GermNerve n (k+1)) :
    differentiate (germFace n k i p) = linearFace n k i (differentiate p) :=
  differentiate_restrict n i.succAbove p

theorem differentiate_continuous (n k : ℕ) : Continuous (@differentiate s n k) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i => continuous_pi fun j =>
    (derivative_continuous n).comp
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val.snd))

/-- The quotient normal map is continuous directly on the defining pieces. -/
theorem normal_continuous (n : ℕ) : Continuous (normal n) := by
  rw [(isQuotientMap_quot_mk (r := Face (germFace n))).continuous_iff]
  apply continuous_sigma_iff.mpr
  intro k
  exact (continuous_quot_mk (r := Face (linearFace n))).comp
    ((continuous_sigmaMk («σ» := fun j => Δ j × LinearNerve n j) (i := k)).comp
      (continuous_fst.prodMk ((differentiate_continuous n k).comp continuous_snd)))

end Reindex
end RegularityProfile.Audit
