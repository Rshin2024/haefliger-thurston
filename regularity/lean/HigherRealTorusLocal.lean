import HigherRealTorusPair

/-! The weighted contraction on a small torus ball. Lift the periodic
input to a single Euclidean copy and periodize the enlarged output. -/

noncomputable section
namespace HaefligerThurston.TorusJets
open Smooth Prefix.Phase Metric WeightedCE WeightedCE.Grading

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Frame ι) (J : Type)

theorem closed : Closed (D ι J) (fields b J) := fun _ h _ k => fields_closed h k
abbrev Global := Loop (closed b J)
abbrev weight := Loop.grading (closed b J)
abbrev localSpace (S : Set (Flat b)) := Loop.zone (closed b J) (site (support b S) J)
abbrev ideal (c : Space ι) (r : ℝ) := Jets.lifted (disk c r) (Vars ι J)

variable {b} {c : Space ι} {r R : ℝ}

def chartPair (hr : 0 < r) (hrR : r < R) (hR : R < rad b) (c : Space ι) :
    Pair (closed b J) (site (support b (closedBall (π b c) r)) J)
      (site (support b (closedBall (π b c) R)) J) (ideal J c r) (ideal J c R) where
  f := localize b c hr (hrR.trans hR) J
  g := (periodize b c (hr.trans hrR) hR J).codRestrict _ (periodize_per _ _ _ _)
  into _ _ hx := localize_mem _ _ hx
  back _ hx := periodize_mem _ _ hx
  fixed x hp hx := by
    let X := localize b c hr (hrR.trans hR) J x
    have h₁ : X ∈ site (disk c r) J := localize_mem _ _ hx
    have h₂ : X ∈ site (disk c R) J := site_mono (skirt c hr hrR).sub h₁
    exact (periodize_equal (hr.trans hrR) hR (hrR.trans hR) hr h₂ h₁).trans
      (periodize_localize hr _ hp hx)
  lieF _ hp hx _ hq hy := localize_lie _ _ hp hq hx hy
  lieG _ hx _ hy := periodize_lie _ _ hx hy

theorem euclidean (c : Space ι) (hr : 0 < r) (hrR : r < R) :
    UniformLocal (WeightedJets.weights (D ι J))
      (WeightedJets.localFields (D ι J) (ideal J c r))
      (WeightedJets.localFields (D ι J) (ideal J c R)) (Fintype.card ι) := by
  let F := fun a : Set.Ioi (0:ℝ) => ideal J c a.val
  have hs (a) : Jets.Stable (D ι J) (F a) := Jets.lift_stable (disk_stable c _) _
  let hp := fun (a d : Set.Ioi (0:ℝ)) (e : a < d) =>
    (skirt c a.property (show a.val < d.val from e)).lift (Vars ι J)
  exact WeightedJets.contract (D ι J) F hs hp ⟨r,hr⟩ ⟨R,hr.trans hrR⟩ hrR

theorem in_chart (z : Flat b) (hr : 0 < r) (hrR : r < R) (hR : R < rad b) :
    UniformLocal (weight b J)
      (localSpace b J (closedBall z r)) (localSpace b J (closedBall z R)) (Fintype.card ι) := by
  obtain ⟨v,rfl⟩ := surj_π b z
  exact (chartPair J hr hrR hR v).transfer (euclidean J v hr hrR)

end HaefligerThurston.TorusJets
