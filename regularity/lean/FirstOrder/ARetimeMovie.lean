import FirstOrder.ARetimeCore
import FiniteDirect.FoldGraph

/-! The affine height on a prism interpolates between the original
simplex parameter and its normalized square. Only the original face
inclusions, not degeneracies, need to commute with this interpolation. -/

noncomputable section
namespace HTFirst.A
open FiniteTransport FiniteOrderTools Strip
open FiniteTransport.Box.Fold (Mark bit clock clock_comp clock_true clock_false constant)

variable {n k m l : ℕ} {I : Type}

private def mixTime (s : Δ k) (h : Set.Icc (0:ℝ) 1) : Δ k :=
  ⟨(1 - h.val) • s.val + h.val • (rho s).val,
    (convex_stdSimplex ℝ _ ) s.property (rho s).property
      (sub_nonneg.mpr h.property.2) h.property.1 (sub_add_cancel _ _)⟩

private lemma mixTime_face (i : Fin (k+2)) (s : Δ k) (h : Set.Icc (0:ℝ) 1) :
    mixTime (stdSimplex.map i.succAbove s) h = stdSimplex.map i.succAbove (mixTime s h) := by
  apply Subtype.ext
  change (1 - h.val) • (stdSimplex.map i.succAbove s).val +
      h.val • (rho (stdSimplex.map i.succAbove s)).val =
    FunOnFinite.linearMap ℝ ℝ i.succAbove ((1 - h.val) • s.val + h.val • (rho s).val)
  rw [rho_face,map_add,map_smul,map_smul]
  rfl

private def rtParam (v : Mark m k) (s : Δ m) : Δ k :=
  mixTime (stdSimplex.map (Prod.fst ∘ v) s) (clock v s)

private def rtExt (v : Mark m k) (s : Parameters m) : Parameters k :=
  let u := FunOnFinite.linearMap ℝ ℝ (Prod.fst ∘ v) s
  let h := FunOnFinite.linearMap ℝ ℝ (bit v) s 0
  (1 - h) • u + h • (R k u).val

private lemma rtExt_smooth (v : Mark m k) : ContDiff ℝ 1 (rtExt v) := by
  have hu : ContDiff ℝ 1 (fun s : Parameters m => FunOnFinite.linearMap ℝ ℝ (Prod.fst ∘ v) s) :=
    (FunOnFinite.linearMap ℝ ℝ (Prod.fst ∘ v)).toContinuousLinearMap.contDiff
  have hh : ContDiff ℝ 1 (fun s : Parameters m => FunOnFinite.linearMap ℝ ℝ (bit v) s 0) :=
    (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.comp
      (FunOnFinite.linearMap ℝ ℝ (bit v)).toContinuousLinearMap.contDiff
  exact ((contDiff_const.sub hh).smul hu).add (hh.smul ((R_smooth k).comp hu))

private lemma rtParam_comp (v : Mark m k) (w : V l → V m) (s : Δ l) :
    rtParam v (stdSimplex.map w s) = rtParam (v ∘ w) s := by
  rw [rtParam,stdSimplex.map_comp_apply,clock_comp]
  rfl

private lemma rtParam_side (i : Fin (k+2)) (v : Mark m k) (s : Δ m) :
    stdSimplex.map i.succAbove (rtParam v s) = rtParam (sideMap i ∘ v) s := by
  rw [rtParam,←mixTime_face,stdSimplex.map_comp_apply]
  rfl

private lemma rtParam_true (s : Δ k) : rtParam (constant k true) s = rho s := by
  change mixTime (stdSimplex.map id s) (clock (constant k true) s) = _
  rw [stdSimplex.map_id_apply, clock_true]
  apply Subtype.ext
  change (1 - (1:ℝ)) • s.val + (1:ℝ) • (rho s).val = _
  simp

private lemma rtParam_false (s : Δ k) : rtParam (constant k false) s = s := by
  change mixTime (stdSimplex.map id s) (clock (constant k false) s) = _
  rw [stdSimplex.map_id_apply, clock_false]
  apply Subtype.ext
  change (1 - (0:ℝ)) • s.val + (0:ℝ) • (rho s).val = _
  simp

def rtMovie (n : ℕ) (I : Type) : Movie (obj n I) (obj n I) where
  ok _ := True
  run u v := reArr u (rtParam v) (rtExt v) (rtExt_smooth v) (fun _ => rfl)
  face {k m u} _ i v := by
    apply Subtype.ext
    funext j
    apply Subtype.ext
    funext a b
    change (u.val j).val (rtParam v (stdSimplex.map i.succAbove a))
      (rtParam v (stdSimplex.map i.succAbove b)) =
      (u.val j).val (rtParam (v ∘ i.succAbove) a) (rtParam (v ∘ i.succAbove) b)
    rw [rtParam_comp,rtParam_comp]
  side {k m u} _ i v := by
    apply Subtype.ext
    funext j
    apply Subtype.ext
    funext a b
    change (u.val j).val (stdSimplex.map i.succAbove (rtParam v a))
      (stdSimplex.map i.succAbove (rtParam v b)) =
      (u.val j).val (rtParam (sideMap i ∘ v) a) (rtParam (sideMap i ∘ v) b)
    rw [rtParam_side,rtParam_side]

lemma rtMovie_true (u : Arr n I k) : (rtMovie n I).endpoint true u = retime u := by
  apply Subtype.ext
  funext j
  apply Subtype.ext
  funext a b
  change (u.val j).val (rtParam (constant k true) a) (rtParam (constant k true) b) =
    (u.val j).val (rho a) (rho b)
  rw [rtParam_true,rtParam_true]

lemma rtMovie_false (u : Arr n I k) : (rtMovie n I).endpoint false u = u := by
  apply Subtype.ext
  funext j
  apply Subtype.ext
  funext a b
  change (u.val j).val (rtParam (constant k false) a) (rtParam (constant k false) b) =
    (u.val j).val a b
  rw [rtParam_false,rtParam_false]

end HTFirst.A
