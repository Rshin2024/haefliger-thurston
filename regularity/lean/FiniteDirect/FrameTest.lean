import FiniteDirect.Order
import FiniteDirect.FrameRegistry

/-! A uniform neighborhood of the original coordinates and frames. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology unitInterval ContDiff
open Hur Filter Set

variable {n m : ℕ} {X : Type} [TopologicalSpace X]
namespace Front

variable {d : FramedCover n m X} {b : Buffer d} {x : X}

abbrev Inc (n m : ℕ) := Model n →L[ℝ] Param n m

abbrev vert (n m : ℕ) : Inc n m := ContinuousLinearMap.inr ℝ _ _

def jet (p : Patch n m) (i : IX m) (C : Param n m) (J : Inc n m) : Op n :=
  (fderiv ℝ (p.read i) C).comp J

lemma jet_cont {p : Patch n m} (i : IX m) {C : Param n m} (h : p.Valid C) (J : Inc n m) :
    ContinuousAt (fun z : Param n m × Inc n m => jet p i z.1 z.2) (C,J) :=
  (((h.smooth i).continuousAt_fderiv (by simp)).comp continuousAt_fst).clm_comp continuousAt_snd

lemma jet_rule (p : Patch n m) (i j : IX m) {C : Param n m} (h : p.Valid C) (J : Inc n m) :
    (derivative (p.edge i j C)).val * jet p i C J = jet p j C J :=
  congrArg (fun T : Param n m →L[ℝ] Model n => T.comp J) (h.dRead i j)

structure Good (D : Registry b) (x : X) (C : Param n m) (J : Inc n m) : Prop where
  valid : ∀ t, x ∈ D.area t → (D.p t).Valid C
  agree : ∀ t u, x ∈ D.area t → x ∈ D.area u → (D.p t).Agree (D.p u) b x C
  unit : ∀ t, x ∈ D.area t → ∀ i, x ∈ b.L i → IsUnit (jet (D.p t) i C J)

namespace Good

variable {D : Registry b} {C : Param n m} {J : Inc n m}

lemma center (D : Registry b) (x : X) : Good D x (central d x) (vert n m) := by
  refine ⟨fun t ht => (D.fits t x ht).valid,
    fun t u ht hu => (D.fits t x ht).agree (D.fits u x hu),?_⟩
  intro t ht i hi
  have a := D.fits t x ht
  exact ⟨d.M i x,(a.slope_eq (a.includes i hi)).symm⟩

lemma near (h : Good D x C J) :
    ∀ᶠ z in 𝓝 (C,J), Good D x z.1 z.2 := by
  have h₁ : ∀ᶠ z in 𝓝 (C,J), ∀ t, x ∈ D.area t → (D.p t).Valid z.1 :=
    eventually_all.mpr fun t => eventually_all.mpr fun ht =>
      continuousAt_fst.eventually (h.valid t ht).near
  have h₂ : ∀ᶠ z in 𝓝 (C,J), ∀ t u, x ∈ D.area t → x ∈ D.area u →
      (D.p t).Agree (D.p u) b x z.1 :=
    eventually_all.mpr fun t => eventually_all.mpr fun u =>
      eventually_all.mpr fun ht => eventually_all.mpr fun hu =>
        continuousAt_fst.eventually (h.agree t u ht hu).near
  have h₃ : ∀ᶠ z in 𝓝 (C,J), ∀ t, x ∈ D.area t → ∀ i, x ∈ b.L i →
      IsUnit (jet (D.p t) i z.1 z.2) :=
    eventually_all.mpr fun t => eventually_all.mpr fun ht =>
      eventually_all.mpr fun i => eventually_all.mpr fun hi =>
        (jet_cont i (h.valid t ht) J).eventually
          (Units.isOpen.eventually_mem (h.unit t ht i hi))
  filter_upwards [h₁,h₂,h₃] with z h₁ h₂ h₃ using ⟨h₁,h₂,h₃⟩

lemma mono {y : X} (h : Good D x C J) (h₁ : ∀ t, y ∈ D.area t → x ∈ D.area t)
    (h₂ : ∀ i, y ∈ b.L i → x ∈ b.L i) : Good D y C J :=
  ⟨fun t ht => h.valid t (h₁ t ht),
    fun t u ht hu => (h.agree t u (h₁ t ht) (h₁ u hu)).tighter h₂,
    fun t ht i hi => h.unit t (h₁ t ht) i (h₂ i hi)⟩

lemma open_good (D : Registry b) :
    IsOpen {p : X × Param n m × Inc n m | Good D p.1 p.2.1 p.2.2} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨y,c,j⟩ (h : Good D y c j)
  filter_upwards [continuousAt_fst.eventually (D.nearby y),
    continuousAt_fst.eventually (b.near y),continuousAt_snd.eventually h.near]
    with z h₁ h₂ hg using hg.mono h₁ h₂
end Good

end Front
end FiniteOrderTools.FiniteGerms
