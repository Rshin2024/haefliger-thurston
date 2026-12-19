import FactorCutoff
import FactorDiscard
import FactorPrincipal
import Mathlib.Tactic.Abel

/-!
# Exact differentiated transport identities

The top derivatives here are those of the actual smooth partial
products and transports. The four errors are the two explicit chain
remainders and the two cutoff remainders already isolated separately.
-/

noncomputable section
namespace HaefligerThurston.Factor.Geometry.Data
open Partitions
open scoped ContDiff

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {a : Atlas X} {δ η ε : ℝ} {g : X → X} (b : Data a δ η ε g)
  {r : ℕ}

def directions (i : Fin a.m) (x : X) (v : Fin r → X) :=
  fun l => fderiv ℝ (b.T i) x (v l)

def transported (i : Fin a.m) (x : X) (v : Fin r → X) :=
  iteratedFDeriv ℝ r g (b.T i x) (b.directions i x v)

def implicitLower (i : Fin a.m) (x : X) (v : Fin r → X) :=
  cutoffError (a.ψ i.val) g (b.T i x) (b.directions i x v) +
  err (b.Q i.castSucc) (b.T i) v x

def explicitLower (i : Fin a.m) (x : X) (v : Fin r → X) :=
  cutoffError (a.ρ i) g (b.T i x) (b.directions i x v) +
  err (a.ρ i • g) (b.T i) v x

lemma implicit_composition (i : Fin a.m) (hr : 1 < r) (x : X) (v : Fin r → X) :
    iteratedFDeriv ℝ r (b.Q i.castSucc ∘ (b.T i)) x v =
      (1+δ)⁻¹ • iteratedFDeriv ℝ r (b.Φ i.val) x v := by
  let c := (4*δ) • a.p i
  have he : b.Q i.castSucc ∘ (b.T i) =
      (1+δ)⁻¹ • (⇑(b.Φ i.val) + fun _ => c) :=
    funext fun y => (b.transport i y).1
  have hconst : ContDiff ℝ ∞ (fun _ : X => c) := contDiff_const
  have hp := (b.product_smooth i.val).1
  have hh : ContDiff ℝ ∞ (⇑(b.Φ i.val) + fun _ => c) := hp.add hconst
  rw [he, scale_top _ hh, add_top hp hconst,
    iteratedFDeriv_const_of_ne (by omega : r ≠ 0), Pi.zero_apply, zero_apply, add_zero]

lemma Q_derivative (i : Fin a.m) (hr : 1 < r) (z : X) (w : Fin r → X) :
    iteratedFDeriv ℝ r (b.Q i.castSucc) z w = iteratedFDeriv ℝ r (a.ψ i.val • g) z w := by
  have he : ⇑(b.Q i.castSucc) = id + a.ψ i.val • g := funext (b.value i.castSucc)
  have h : ContDiff ℝ ∞ (a.ψ i.val • g) := (a.ψ_contDiff _).smul b.smooth
  rw [he,add_top contDiff_id h,id_zero hr,zero_add]

theorem implicit_transport (i : Fin a.m) (hr : 1 < r) (x : X) (v : Fin r → X) :
    fderiv ℝ (b.Q i.castSucc) (b.T i x) (iteratedFDeriv ℝ r (b.T i) x v) =
      (1+δ)⁻¹ • iteratedFDeriv ℝ r (b.Φ i.val) x v -
      a.ψ i.val (b.T i x) • b.transported i x v - b.implicitLower i x v := by
  unfold implicitLower err cutoffError transported directions
  rw [b.implicit_composition i hr,b.Q_derivative i hr]
  abel

lemma explicit_composition (i : Fin a.m) (x : X) (v : Fin r → X) :
    iteratedFDeriv ℝ r (b.Φ (i.val+1)) x v =
      iteratedFDeriv ℝ r (b.Φ i.val) x v +
      (1+δ) • iteratedFDeriv ℝ r ((a.ρ i • g) ∘ (b.T i)) x v := by
  have he : ⇑(b.Φ (i.val+1)) = ⇑(b.Φ i.val) + (1+δ) • ((a.ρ i • g) ∘ (b.T i)) :=
    funext fun y => (b.transport i y).2
  have hs : ContDiff ℝ ∞ ((a.ρ i • g) ∘ (b.T i)) :=
    ((a.smooth i).smul b.smooth).comp (b.T_smooth i).1
  have hh : ContDiff ℝ ∞ ((1+δ) • ((a.ρ i • g) ∘ (b.T i))) := hs.const_smul _
  rw [he,add_top (b.product_smooth _).1 hh,scale_top _ hs]

theorem explicit_transport (i : Fin a.m) (x : X) (v : Fin r → X) :
    iteratedFDeriv ℝ r (b.Φ (i.val+1)) x v =
      iteratedFDeriv ℝ r (b.Φ i.val) x v + (1+δ) •
      (a.ρ i (b.T i x) • b.transported i x v +
       fderiv ℝ (a.ρ i • g) (b.T i x) (iteratedFDeriv ℝ r (b.T i) x v) +
       b.explicitLower i x v) := by
  rw [b.explicit_composition]
  unfold explicitLower err cutoffError transported directions
  congr 2
  abel

end HaefligerThurston.Factor.Geometry.Data
