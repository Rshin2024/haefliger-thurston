import FiniteDirect.RelationsData
import FiniteDirect.RecoveryFrames

/-!
# Relative frames for a board with finitely many marked spheres

Each boundary discrepancy ends at the identity. The extension property
of the board supplies a single continuous correction that agrees with
all prescribed initial discrepancies.
-/
noncomputable section
variable [FiniteDirect.Regularity]

namespace FiniteDirect.Recovery.Relations

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms
open FiniteGerms.ReadCut FiniteGerms.LiftFrame Filter Set
open scoped Topology unitInterval

variable {J ι : Type} {n k : ℕ}

/-- Compare the lift on a single end to the canonical cone frame. -/
private theorem end_ratio (B : Board J ι k) {l : ℕ} (d : FramedCover n l (Edge k))
    (f : C(X B, Framed n)) (c : ι) (hf : ∀ x, f (inc B c x) = d.realize x)
    (F : ∀ p : X B × I, Frame ((f p.1).val.2 p.2))
    (hF : ∀ t, ContinuousOn (fun p => (F p).M t) {p | active t ((f p.1).val.2 p.2)})
    (h₁ : ∀ p : X B × I, p.2 = 1 → ∀ t, active t ((f p.1).val.2 p.2) → (F p).M t = 1) :
    ∃ g : C(Edge k × I,FiniteGerms.GL (Model n)),
      (∀ x, g (x,1) = 1) ∧
      ∀ (x : Edge k) (t : ℝ) (a : IX l), At (d.w x) t a →
        (F (inc B c x,0)).M t * g (x,0) = d.M a x := by
  let H := fun z : X B × I => (f z.1).val.2 z.2
  let e := fun z : Edge k × I => (inc B c z.1,z.2)
  have he (z : Edge k × I) : H (e z) = BoundaryFrame.path d z := by
    change (f (inc B c z.1)).val.2 z.2 = (d.realize z.1).val.2 z.2
    rw [hf]
  let views := fun z => (F (e z)).rebase (he z)
  have hB (t : ℝ) : ContinuousOn (fun z => (views z).M t)
      {z | active t (BoundaryFrame.path d z)} := by
    have ce : Continuous e := ((inc B c).continuous.comp continuous_fst).prodMk continuous_snd
    refine (hF t).comp ce.continuousOn ?_
    intro z hz
    change active t (H (e z))
    rw [he]
    exact hz
  obtain ⟨g,hg⟩ := BoundaryFrame.ratio d views hB
  refine ⟨g,?_,?_⟩
  · intro x
    obtain ⟨t,ht⟩ := BoundaryFrame.terminal d x
    have hu : (views (x,1)).M t = 1 := by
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

variable [Fintype ι] [Fintype J]

/-- Prescribed frames agree on each marked sphere for every live cut. -/
theorem boundary_frames (B : Board J ι k) (hB : Extends B) {m : ι → ℕ} (d : ∀ c, FramedCover n (m c) (Edge k))
    (f : C(X B, Framed n)) (hf : ∀ c x, f (inc B c x) = (d c).realize x) :
    ∃ F : ∀ x : X B, Frame (normalBundle n (f x).val.1),
      (∀ t, ContinuousOn (fun x => (F x).M t)
        {x | Live (bar (FiniteGerms.GL (Model n))) t (normalBundle n (f x).val.1)}) ∧
      ∀ c (x : Edge k) (t : ℝ) (a : IX (m c)), At ((d c).w x) t a →
        (F (inc B c x)).M t = (d c).M a x := by
  let H := fun p : X B × I => (f p.1).val.2 p.2
  have hc : Continuous H :=
    (f.continuous.subtype_val.snd.comp continuous_fst).eval continuous_snd
  have hstart (x : X B) : H (x,0) = normalBundle n (f x).val.1 :=
    (f x).property.1
  have hend (x : X B) : H (x,1) = vertex n := (f x).property.2
  obtain ⟨F,hF,h₁⟩ := lift_paths hc hend
  choose g hg₁ hg₀ using fun c => end_ratio B (d c) f c (hf c) F hF h₁
  obtain ⟨G,hends⟩ := hB (FiniteGerms.GL (Model n)) 1 g hg₁
  let Z := fun x => (F (x,0)).rebase (hstart x)
  have hZ (t : ℝ) : ContinuousOn (fun x => (Z x).M t)
      {x | active t (normalBundle n (f x).val.1)} := by
    refine (hF t).comp (continuous_id.prodMk (continuous_const (y := (0:I)))).continuousOn ?_
    intro x hx
    change active t (H (x,0))
    rw [hstart]
    exact hx
  refine ⟨fun x => BoundaryFrame.adjust (Z x) (G x),
    fun t => (hZ t).mul G.continuous.continuousOn,?_⟩
  intro c x t a ha
  change (F (inc B c x,0)).M t * G (inc B c x) = _
  rw [hends]
  exact hg₀ c x t a ha

end FiniteDirect.Recovery.Relations

