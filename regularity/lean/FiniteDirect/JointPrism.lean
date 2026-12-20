import FiniteDirect.JointAffine

/-!
# Straightening one small jointly regular edge

Two valid triangular transports fill the interpolation square.
The upper and lower diagonal faces are exactly equal. The two end
faces are both constant after right normalization.
-/

noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.JointOne

open Equiv Metric
open scoped ContDiff unitInterval
open FiniteDirect Critical Critical.Component.Square
open FiniteOrderTools.Rapid

variable {n : ℕ} {R : ℝ}

def terminal (z : Simplex n 1) := z.property.perm base (time.symm 1)

def strand (z : Simplex n 1) (t : I) := Pack.disp (z.property.perm base (time.symm t))

def sweep (z : Simplex n 1) (y : I × I) : E n → E n :=
  (1-(y.1:ℝ)) • strand z y.2 + (y.1:ℝ) • ((y.2:ℝ) • strand z 1)

def pair (i j : Fin 3 → Fin 2) (s : Δ 2) : I × I :=
  (time (proj i s), time (proj j s))

theorem strand_pull (z : Simplex n 1) (i : Fin 3 → Fin 2) :
    LocalJoint order (fun s => strand z (time (proj i s))) := by
  have q : LocalJoint order (fun t => Pack.disp (z.property.perm base t)) :=
    field_sub (z.property.joint base) (field_const contDiff_id)
  simp only [strand, Homeomorph.symm_apply_apply]
  exact proj_pull q i

theorem sweep_joint (z : Simplex n 1) (i j : Fin 3 → Fin 2) :
    LocalJoint order (sweep z ∘ pair i j) := by
  have h₁ := field_smul (strand_pull z j) (fun x => 1-value i x)
    (contDiff_const.sub (weight i).contDiff) (fun _ => rfl)
  have h₂ : ContDiff ℝ order (strand z 1) :=
    ((z.property.joint base).spatial _).sub contDiff_id
  exact field_add h₁ (scale_field (scale_field (field_const h₂) j) i)

variable {z : Simplex n 1}

theorem sweep_valid [NeZero n]
    (h : ∀ t, Small order R (1/4) (z.property.perm base t))
    (i j : Fin 3 → Fin 2) :
    ∃ w : Simplex n 2, Presents w (sweep z ∘ pair i j) := by
  have off (s : I) (x : E n) (hx : x ∉ closedBall (0:E n) R) :
      strand z s x = 0 := by
    change z.property.perm base (time.symm s) x - x = 0
    rw [(h _).supp x hx,sub_self]
  have outside (s : Δ 2) (x : E n) (hx : x ∉ closedBall (0:E n) R) :
      (sweep z ∘ pair i j) s x = 0 := by
    simp only [Function.comp_apply,sweep,Pi.add_apply,Pi.smul_apply,
      off _ x hx,smul_zero,add_zero]
  have hs (s : I) : ContDiff ℝ order (strand z s) := (h _).regular.sub contDiff_id
  have hb (s : I) : Size (strand z s) order (1/4) := (h _).size
  have bound (u : I × I) : Size (sweep z u) order (1/4) := by
    have ha : ContDiff ℝ order ((u.2:ℝ) • strand z 1) := (hs 1).const_smul (u.2:ℝ)
    have he : |(u.2:ℝ)| ≤ 1 := by rw [abs_of_nonneg u.2.property.1]; exact u.2.property.2
    exact Component.blend_size (hs u.2) ha (hb u.2) (scaled_abs (hs 1) (hb 1) he) u.1
  exact realize_joint (sweep_joint z i j) outside (by norm_num : (1:ℝ)/4 < 1)
    (fun s => bound (pair i j s))

theorem sweep_zero (z : Simplex n 1) (s : I) (x : E n) :
    x + sweep z (s,0) x = x := by
  have h₀ : time.symm 0 = base := time.symm_apply_eq.mpr rfl
  simp [sweep,strand,h₀,Pack.disp]

theorem sweep_one (z : Simplex n 1) (s : I) (x : E n) :
    x + sweep z (s,1) x = terminal z x := by
  have e : sweep z (s,1) = strand z 1 := by
    change (1-(s:ℝ)) • strand z 1 + (s:ℝ) • ((1:ℝ) • strand z 1) = _
    rw [one_smul,← add_smul,sub_add_cancel,one_smul]
  rw [e]
  exact (Pack.perm_eq_add_disp _ _).symm

theorem sweep_start (z : Simplex n 1) (t : Δ 1) (x : E n) :
    x + sweep z (0,time t) x = z.val base t x := by
  have e : sweep z (0,time t) = Pack.disp (z.property.perm base t) := by
    simp [sweep,strand]
  rw [e,← Pack.perm_eq_add_disp]
  rfl

theorem sweep_finish (z : Simplex n 1) (t : Δ 1) (x : E n) :
    x + sweep z (1,time t) x = x + (time t:ℝ) • (terminal z x - x) := by
  simp [sweep,strand,terminal,Pack.disp]

theorem straight [NeZero n] {M : Type*} [AddCommGroup M] {f : Simplex n 1 → M}
    (hf : TriangleLaw f) (h : ∀ t, Small order R (1/4) (z.property.perm base t)) :
    f z = score f (terminal z) := by
  obtain ⟨w,hw⟩ := sweep_valid h first second
  obtain ⟨v,hv⟩ := sweep_valid h second first
  change Presents w (sweep z ∘ triangle) at hw
  change Presents v ((sweep z ∘ Prod.swap) ∘ triangle) at hv
  have eq : facet w 1 = facet v 1 := by
    apply simplex_ext base
    intro t x
    have a := side_one hw t x
    have b := side_one hv t x
    simp only [Function.comp_apply,Prod.swap_prod_mk,sweep_zero] at a b
    exact a.trans b.symm
  have ends : facet w 0 = facet v 2 := by
    apply simplex_ext base
    intro t y
    obtain ⟨x,hx⟩ := (terminal z).surjective y
    have a := side_zero hw t x
    have b := side_two hv t y
    simp only [Function.comp_apply,Prod.swap_prod_mk,sweep_zero,sweep_one,hx] at a b
    exact a.trans b.symm
  have src : facet w 2 = z := by
    apply simplex_ext base
    intro t x
    have a := side_two hw t x
    rw [sweep_zero,sweep_start] at a
    exact a
  have dest : Affine (facet v 0) (terminal z) := by
    intro t x
    have a := side_zero hv t x
    simp only [Function.comp_apply,Prod.swap_prod_mk,sweep_zero,sweep_finish] at a
    exact a
  have a : f (facet w 0) - f (facet w 1) + f (facet w 2) = 0 := hf w
  have b : f (facet v 0) - f (facet v 1) + f (facet v 2) = 0 := hf v
  rw [eq,ends,src] at a
  rw [score_eq f dest]
  apply sub_eq_zero.mp
  calc
    _ = (f (facet v 2) - f (facet v 1) + f z) -
        (f (facet v 0) - f (facet v 1) + f (facet v 2)) := by abel
    _ = 0 := by rw [a,b,sub_self]

end FiniteTransport.JointOne
