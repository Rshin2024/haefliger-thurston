import Pair.BWindow
import Pair.BLawsAE
import Pair.QAction

/-! Equality of the uncut cotangent rows on tied labels. -/
namespace HTPair.Coeffs
open MeasureTheory

variable {d : Shape} {G : Type} [Group G] [Countable G] {P : Dynamics d G}
    {F : Fin d.p → G} {flatG : G → Prop}

private theorem laws_at_cov (D : Coeffs P F flatG) (a : G) :
    ∀ᵐ x : P.Y × E d ∂P.measure, ∀ h : P.cov a x.1 x.2 ∈ window d,
      B.LawsAt D x.1 (⟨_,h⟩ : Freq d) := by
  have he := B.window_ae P (fun y q => B.LawsAt D (P.T a⁻¹ y) q) (B.laws_ae D a⁻¹)
  filter_upwards [(P.lift_preserve a).quasiMeasurePreserving.ae he] with x hx
  intro h
  have h' := hx h
  change B.LawsAt D (P.T a⁻¹ (P.T a x.1)) (⟨_,h⟩ : Freq d) at h'
  rwa [← P.T_mul, inv_mul_cancel, P.T_one] at h'

lemma Kraw_tie (D : Coeffs P F flatG) (j : G × Fin d.p) (a b : G) :
    ∀ᵐ x ∂P.measure, P.tie x.1 a b → D.Kraw j x a = D.Kraw j x b := by
  filter_upwards [laws_at_cov D a] with x hx
  intro h
  have hq : P.cov b x.1 x.2 = P.cov a x.1 x.2 :=
    congrArg Prod.snd (P.lift_tie (z := x) h).symm
  have hJ : P.J b x.1 = P.J a x.1 :=
    congrArg (fun A : Matrix d => A.det) (P.tie_A h).symm
  unfold Kraw
  by_cases hw : P.cov a x.1 x.2 ∈ window d
  · have hw' : P.cov b x.1 x.2 ∈ window d := hq.symm ▸ hw
    have he : (⟨_,hw'⟩ : Freq d) = ⟨_,hw⟩ := Subtype.ext hq
    rw [dite_eq_left hw, dite_eq_left hw', hJ, he, (hx hw).tied j.1 j.2 a b h]
  · have hw' : P.cov b x.1 x.2 ∉ window d := hq.symm ▸ hw
    rw [dite_eq_right hw, dite_eq_right hw']

end HTPair.Coeffs

