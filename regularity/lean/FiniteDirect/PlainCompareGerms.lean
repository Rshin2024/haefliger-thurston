import FiniteDirect.PlainQuestion
import FiniteDirect.GermDerivative

/-!
# The independently presented germ space has the same topology

Each chart is sent to the very same partial homeomorphism. Both maps
out of the quotient are checked on all open sheets.
-/
noncomputable section
namespace PlainFiniteHaefliger
open scoped Topology
open FiniteOrderTools
variable [FiniteDirect.Regularity] {n : ℕ}

def chart (f : Chart n) : FiniteGerms.Chart (E n) :=
  ⟨f.val,f.property.1,f.property.2⟩

def chartBack (f : FiniteGerms.Chart (E n)) : Chart n :=
  ⟨f.map,f.smooth,f.back⟩

def forward : Arrow n → FiniteGerms.Arrow (E n) :=
  Quot.lift (fun a : Sample n => FiniteGerms.germ (chart a.1) a.2.val a.2.property)
    (fun _ _ h => FiniteGerms.germ_eq.mpr h)

def backward : FiniteGerms.Arrow (E n) → Arrow n :=
  Quotient.lift (fun a : FiniteGerms.Samples (E n) => germ (chartBack a.1) a.2.val a.2.property)
    (fun _ _ h => Quot.sound (show same _ _ from h))

def arrowHomeo (n : ℕ) : Arrow n ≃ₜ FiniteGerms.Arrow (E n) where
  toFun := forward
  invFun := backward
  left_inv z := by induction z using Quot.ind; rfl
  right_inv z := by induction z using Quotient.inductionOn; rfl
  continuous_toFun := by
    rw [(isQuotientMap_quot_mk (r:=@same _ n)).continuous_iff]
    exact continuous_sigma_iff.mpr fun f => FiniteGerms.sheet_continuous (chart f)
  continuous_invFun := FiniteGerms.continuous_on_sheets.mpr fun f =>
    (continuous_quot_mk (r:=@same _ n)).comp
      (continuous_sigmaMk («σ»:=fun g : Chart n => ↥g.val.source) (i:=chartBack f))

lemma forward_source (a : Arrow n) : FiniteGerms.src (forward a) = source a := by
  induction a using Quot.ind
  rfl

lemma forward_target (a : Arrow n) : FiniteGerms.tgt (forward a) = target a := by
  induction a using Quot.ind
  rfl

lemma forward_derivative (a : Arrow n) :
    (FiniteGerms.derivative (forward a)).val = derivative a := by
  induction a using Quot.ind
  rfl

lemma forward_identity (x : E n) : forward (identity x) = FiniteGerms.unit x := rfl

lemma composite_iff (a b c : Arrow n) : Composite a b c ↔
    FiniteGerms.RepresentsProduct (forward a) (forward b) (forward c) := by
  constructor
  · rintro ⟨f,g,x,h,j,rfl,rfl,rfl⟩
    exact ⟨chart f,chart g,x,h,j,rfl,rfl,rfl⟩
  rintro ⟨f,g,x,h,j,e₁,e₂,e₃⟩
  exact ⟨chartBack f,chartBack g,x,h,j,(arrowHomeo n).injective e₁,
    (arrowHomeo n).injective e₂,(arrowHomeo n).injective e₃⟩

theorem derivative_continuous (n : ℕ) : Continuous (@derivative _ n) :=
  ((FiniteGerms.continuous_linearPart).comp (arrowHomeo n).continuous).congr
    (fun a => forward_derivative a)

end PlainFiniteHaefliger
