import FiniteDirect.Order
import FiniteDirect.BoxObject
import FiniteDirect.StripAffine

/-! Arbitrary affine parameter simplices on transverse chart germs. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Box
open FiniteOrderTools Strip Plaque Filter
open AffinePlot (Point interpolate bary corner bary_comp)
open scoped Topology ContDiff

variable {j k m n : ℕ} {R : Region n} {T U : Data n k}

def affineData (v : V m → Point k) (T : Data n k) : Data n m :=
  fun a b => T (bary v a) (bary v b)

omit [FiniteDirect.Regularity] in
lemma affineContinuous (v : V m → Point k) :
    Continuous (bary v : Δ m → Δ k) :=
  ((interpolate v).continuous.comp continuous_subtype_val).subtype_mk _

omit [FiniteDirect.Regularity] in
lemma here_affine (v : V m → Point k) {a : Δ m} {x : E n}
    (h : Here T U (bary v a) x) : Here (affineData v T) (affineData v U) a x := by
  have c : Continuous (fun z : Δ m × Δ m × E n => (bary v z.1,bary v z.2.1,z.2.2)) :=
    ((affineContinuous v).comp continuous_fst).prodMk
      (((affineContinuous v).comp continuous_snd.fst).prodMk continuous_snd.snd)
  exact (c.tendsto (a,a,x)).eventually h

omit [FiniteDirect.Regularity] in
lemma EqOn.affine (h : EqOn R T U) (v : V m → Point k) :
    EqOn R (affineData v T) (affineData v U) := fun _ _ hx => here_affine v (h _ _ hx)

lemma Valid.affine (h : Valid R T) (v : V m → Point k) : Valid R (affineData v T) := by
  refine ⟨fun a x hx => ?_,fun a x hx => here_affine v (h.fixed _ x hx)⟩
  obtain ⟨φ,ψ,c⟩ := h.chart (bary v a) x hx
  let P (p : Parameters m × E n) := (interpolate v p.1,p.2)
  have hp : ContDiff ℝ FiniteDirect.order P :=
    ((interpolate v).contDiff.comp contDiff_fst).prodMk contDiff_snd
  refine ⟨φ ∘ P, ψ ∘ P, ?_, c.center, ?_, ?_⟩
  · obtain ⟨W,ho,hw,dφ,dψ⟩ := c.smooth
    exact ⟨P ⁻¹' W,ho.preimage hp.continuous,hw,
      dφ.comp hp.contDiffOn (Set.mapsTo_preimage _ _),
      dψ.comp hp.contDiffOn (Set.mapsTo_preimage _ _)⟩
  · have e : Continuous (fun z : Δ m × E n => (bary v z.1,z.2)) :=
      ((affineContinuous v).comp continuous_fst).prodMk continuous_snd
    exact (e.tendsto (a,x)).eventually c.inverse
  have e : Continuous (fun z : Δ m × Δ m × E n => (bary v z.1,bary v z.2.1,z.2.2)) :=
    ((affineContinuous v).comp continuous_fst).prodMk
      (((affineContinuous v).comp continuous_snd.fst).prodMk continuous_snd.snd)
  exact (e.tendsto (a,a,x)).eventually c.transport

omit [FiniteDirect.Regularity] in
lemma bary_vertex (v : V m → V k) (a : Δ m) :
    bary (corner ∘ v) a = stdSimplex.map v a := by
  apply Subtype.ext
  funext i
  erw [AffinePlot.bary_at]
  change _ = FunOnFinite.linearMap ℝ ℝ v a.val i
  rw [FunOnFinite.linearMap_apply_apply]
  simp [Pi.single_apply,Finset.sum_filter,eq_comm]

def affine (R : Region n) : Strip.Affine (obj R) where
  read v u := ofData R (affineData v (rep u)) ((valid u).affine v)
  vertex v u := by
    apply ofData_eq.mpr
    have e : affineData (corner ∘ v) (rep u) = restrictData v (rep u) := by
      funext a b
      rw [affineData,bary_vertex,bary_vertex]
      rfl
    rw [e]
    exact EqOn.refl _ _
  comp u v t := by
    apply ofData_eq.mpr
    have e : affineData (fun i => bary u (v i)) (rep t) =
        affineData v (affineData u (rep t)) := by
      funext a b
      exact (congrArg₂ (rep t) (bary_comp u v a) (bary_comp u v b)).symm
    rw [e]
    exact (rep_ofData _ _ _).affine v

lemma rep_affine (v : V m → Point k) (u : Germ R k) :
    EqOn R (rep ((affine R).read v u)) (fun a b => rep u (bary v a) (bary v b)) :=
  rep_ofData _ _ _

end FiniteTransport.Box
