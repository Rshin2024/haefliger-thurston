import FiniteDirect.CylinderData
import FiniteDirect.RecoveryFrames

/-!
# Relative frame lifting on a cylinder

Each boundary lift gives a right discrepancy that ends at the identity.
The product of the first discrepancy with the reversed second one has
exactly the requested endpoint values. The two label sets are independent.
-/
noncomputable section
variable [FiniteDirect.Regularity]

namespace FiniteDirect.Recovery.Cylinder

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms
open FiniteGerms.ReadCut FiniteGerms.LiftFrame Filter Set
open scoped Topology unitInterval

variable {n k : ℕ}

/-- Compare the lift on a single end to the canonical cone frame. -/
private theorem end_ratio {l : ℕ} (d : FramedCover n l (Edge k))
    (f : C(X k, Framed n)) (c : Bool) (hf : ∀ x, f (inc c x) = d.realize x)
    (F : ∀ p : X k × I, Frame ((f p.1).val.2 p.2))
    (hF : ∀ t, ContinuousOn (fun p => (F p).M t) {p | active t ((f p.1).val.2 p.2)})
    (h₁ : ∀ p : X k × I, p.2 = 1 → ∀ t, active t ((f p.1).val.2 p.2) → (F p).M t = 1) :
    ∃ g : C(Edge k × I,FiniteGerms.GL (Model n)),
      (∀ x, g (x,1) = 1) ∧
      ∀ (x : Edge k) (t : ℝ) (a : IX l), At (d.w x) t a →
        (F (inc c x,0)).M t * g (x,0) = d.M a x := by
  let H := fun z : X k × I => (f z.1).val.2 z.2
  let e := fun z : Edge k × I => (inc c z.1,z.2)
  have he (z : Edge k × I) : H (e z) = BoundaryFrame.path d z := by
    change (f (inc c z.1)).val.2 z.2 = (d.realize z.1).val.2 z.2
    rw [hf]
  let B := fun z => (F (e z)).rebase (he z)
  have hB (t : ℝ) : ContinuousOn (fun z => (B z).M t)
      {z | active t (BoundaryFrame.path d z)} := by
    have ce : Continuous e := ((inc c).continuous.comp continuous_fst).prodMk continuous_snd
    refine (hF t).comp ce.continuousOn ?_
    intro z hz
    change active t (H (e z))
    rw [he]
    exact hz
  obtain ⟨g,hg⟩ := BoundaryFrame.ratio d B hB
  refine ⟨g,?_,?_⟩
  · intro x
    obtain ⟨t,ht⟩ := BoundaryFrame.terminal d x
    have hu : (B (x,1)).M t = 1 := by
      apply h₁ (e (x,1)) rfl t
      change active t (H (e (x,1)))
      rw [he]
      exact BoundaryFrame.live d ht
    have eq := hg _ _ _ ht
    rw [hu,one_mul,BoundaryFrame.seq,append_last] at eq
    exact eq
  · intro x t a ha
    have hi := BoundaryFrame.initial d ha
    exact (hg _ _ _ hi).trans (BoundaryFrame.original d _ _ (at_pos hi).ne')

/-- A simultaneous exact match at both ends, with no equality of the slot counts. -/
theorem boundary_frames {m : Bool → ℕ} (d : ∀ c, FramedCover n (m c) (Edge k))
    (f : C(X k, Framed n)) (hf : ∀ c x, f (inc c x) = (d c).realize x) :
    ∃ F : ∀ x : X k, Frame (normalBundle n (f x).val.1),
      (∀ t, ContinuousOn (fun x => (F x).M t)
        {x | Live (bar (FiniteGerms.GL (Model n))) t (normalBundle n (f x).val.1)}) ∧
      ∀ c (x : Edge k) (t : ℝ) (a : IX (m c)), At ((d c).w x) t a →
        (F (inc c x)).M t = (d c).M a x := by
  let _ : CompactSpace (Edge k) := (sphereHomeo k).symm.compactSpace
  let H := fun p : X k × I => (f p.1).val.2 p.2
  have hc : Continuous H :=
    (f.continuous.subtype_val.snd.comp continuous_fst).eval continuous_snd
  have hstart (x : X k) : H (x,0) = normalBundle n (f x).val.1 :=
    (f x).property.1
  have hend (x : X k) : H (x,1) = vertex n := (f x).property.2
  obtain ⟨F,hF,h₁⟩ := lift_paths hc hend
  choose g hg₁ hg₀ using fun c => end_ratio (d c) f c (hf c) F hF h₁
  let G := fun p : X k => g false (p.2,p.1) * g true (p.2,unitInterval.symm p.1)
  have hG : Continuous G :=
    ((g false).continuous.comp (continuous_snd.prodMk continuous_fst)).mul
      ((g true).continuous.comp (continuous_snd.prodMk
        (unitInterval.continuous_symm.comp continuous_fst)))
  have hends (c : Bool) (x : Edge k) : G (inc c x) = g c (x,0) := by
    cases c with
    | false =>
      change g false (x,0) * g true (x,unitInterval.symm 0) = _
      rw [unitInterval.symm_zero,hg₁,mul_one]
    | true =>
      change g false (x,1) * g true (x,unitInterval.symm 1) = _
      rw [unitInterval.symm_one,hg₁,one_mul]
  let Z := fun x => (F (x,0)).rebase (hstart x)
  have hZ (t : ℝ) : ContinuousOn (fun x => (Z x).M t)
      {x | active t (normalBundle n (f x).val.1)} := by
    refine (hF t).comp (continuous_id.prodMk (continuous_const (y := (0:I)))).continuousOn ?_
    intro x hx
    change active t (H (x,0))
    rw [hstart]
    exact hx
  refine ⟨fun x => BoundaryFrame.adjust (Z x) (G x),
    fun t => (hZ t).mul hG.continuousOn,?_⟩
  intro c x t a ha
  change (F (inc c x,0)).M t * G (inc c x) = _
  rw [hends]
  exact hg₀ c x t a ha

end FiniteDirect.Recovery.Cylinder
