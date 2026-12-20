import FiniteDirect.Order
import FiniteDirect.LiftFrameUnit

/-!
# Squares of paths with a common null right edge

Work in the compact-open space C(X,W) to keep the homotopy continuous
in the family parameter, with both endpoints fixed for every parameter.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.LiftFrame
open scoped Topology unitInterval

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W]
  {b : C(X,W)} {w : W}

private def transpose (l : C(X,C(I,W)))
    (h₀ : ∀ x, l x 0 = b x) (h₁ : ∀ x, l x 1 = w) :
    Path b (ContinuousMap.const X w) where
  toFun t := ⟨fun x => l x t, l.continuous.eval continuous_const⟩
  continuous_toFun := ContinuousMap.continuous_of_continuous_uncurry _
    ((l.continuous.comp continuous_snd).eval continuous_fst)
  source' := ContinuousMap.ext h₀
  target' := ContinuousMap.ext h₁

omit [FiniteDirect.Regularity] in
theorem family_square [LocallyCompactSpace X] (l q : C(X,C(I,W)))
    (hl₀ : ∀ x, l x 0 = b x) (hl₁ : ∀ x, l x 1 = w)
    (hq₀ : ∀ x, q x 0 = b x) (hq₁ : ∀ x, q x 1 = w)
    (r : Path w w) (hr : r.Homotopic (Path.refl w))
    (S : X × I × I → W) (hS : Continuous S)
    (bottom : ∀ x t, S (x,t,0) = l x t)
    (left : ∀ x t, S (x,0,t) = q x t)
    (right : ∀ x t, S (x,1,t) = r t)
    (top : ∀ x t, S (x,t,1) = w) :
    ∃ H : l.Homotopy q, ∀ s x, H (s,x) 0 = b x ∧ H (s,x) 1 = w := by
  let p := transpose l hl₀ hl₁
  let v := transpose q hq₀ hq₁
  let c : C(W,C(X,W)) := ⟨ContinuousMap.const X,ContinuousMap.continuous_const'⟩
  let a := r.map c.continuous
  let F (t : I × I) : C(X,W) :=
    ⟨fun x => S (x,t), hS.comp (continuous_id.prodMk continuous_const)⟩
  have hf : Continuous F :=
    ContinuousMap.continuous_of_continuous_uncurry _ (hS.comp continuous_swap)
  have hpa := square p v a F hf
    (fun t => ContinuousMap.ext fun x => bottom x t)
    (fun t => ContinuousMap.ext fun x => left x t)
    (fun t => ContinuousMap.ext fun x => right x t)
    (fun t => ContinuousMap.ext fun x => top x t)
  have ha : a.Homotopic (Path.refl (ContinuousMap.const X w)) := hr.map c
  have hp : p.Homotopic v := (Path.Homotopic.trans_refl p).symm.trans
    (((Path.Homotopic.refl p).hcomp ha.symm).trans hpa)
  obtain ⟨K⟩ := hp
  let H (u : I × X) : C(I,W) :=
    ⟨fun t => K (u.1,t) u.2, (K.continuous.comp
      (continuous_const.prodMk continuous_id)).eval continuous_const⟩
  have hH : Continuous H := ContinuousMap.continuous_of_continuous_uncurry _
    ((K.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).eval
      (continuous_snd.comp continuous_fst))
  refine ⟨{
    toFun := H
    continuous_toFun := hH
    map_zero_left := fun x => ContinuousMap.ext fun t =>
      ContinuousMap.congr_fun (K.apply_zero t) x
    map_one_left := fun x => ContinuousMap.ext fun t =>
      ContinuousMap.congr_fun (K.apply_one t) x }, ?_⟩
  exact fun s x => ⟨ContinuousMap.congr_fun (K.source s) x,
    ContinuousMap.congr_fun (K.target s) x⟩

end FiniteOrderTools.FiniteGerms.LiftFrame
