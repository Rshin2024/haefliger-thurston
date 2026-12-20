import FiniteDirect.Recovery

/-!
# Fixed local coordinates of a recovered disk

The registry may change its selected patch discontinuously. The good
condition at the spatial origin, together with permission for the nearby
coefficients, makes two such readings agree as full spatial germs.
-/

noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteDirect.Recovery

open FiniteOrderTools Hur FiniteGerms FiniteGerms.Front
open FiniteTransport Filter Set
open scoped Topology ContDiff

variable {n m k : ℕ} {u : Fin (k+2) → Cell n k}
    {d : FramedCover n m (Disk k)} {b : Buffer d} {D : Registry b}
    {x : Disk k} {i : IX m}

namespace Sheet

variable (S : Recovery.Sheet u D)

/-- Freeze the registry choice at x while varying the ambient coordinates. -/
def view (x : Disk k) (i : IX m) : View n k := (D.patch x).read i ∘ S.F

theorem active_index (b : Buffer d) (x : Disk k) : ∃ i, x ∈ interior (b.L i) := by
  obtain ⟨i,hi⟩ := d.exists_active x
  exact ⟨i,b.room i (subset_closure hi)⟩

theorem view_smooth (x : Disk k) (i : IX m) :
    ∀ᶠ p in 𝓝 (x.val,(0 : Model n)), ContDiffAt ℝ FiniteDirect.order (S.view x i) p := by
  have hv : (D.patch x).Valid (S.F (x.val,0)) := (S.good x).valid _ (D.picked x)
  filter_upwards [S.smooth.continuous.continuousAt.eventually hv.near] with p hp
  exact (hp.smooth i).comp p S.smooth.contDiffAt

theorem view_unit (hi : x ∈ interior (b.L i)) :
    IsUnit (fderiv ℝ (fun z => S.view x i (x.val,z)) 0) := by
  have hv : (D.patch x).Valid (S.F (x.val,0)) := (S.good x).valid _ (D.picked x)
  have hf : DifferentiableAt ℝ (fun z => S.F (x.val,z)) (0 : Model n) :=
    (S.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
  have hg := ((hv.smooth i).differentiableAt (by simp)).hasFDerivAt
  have he := (hg.comp 0 (f:=fun z => S.F (x.val,z)) hf.hasFDerivAt).fderiv
  change IsUnit (fderiv ℝ ((D.patch x).read i ∘ (fun z => S.F (x.val,z))) 0)
  rw [he]
  exact (S.good x).unit _ (D.picked x) i (interior_subset hi)

theorem view_pair (hi : x ∈ interior (b.L i)) :
    ∃ g : View n k, PairAt (S.view x i) g x.val 0 :=
  inverse_at (S.view_smooth x i) (S.view_unit hi)

/-- The transition map here is a single fixed map, even though the
parameters in the two endpoint formulas will move independently. -/
theorem view_change (x : Disk k) (i j : IX m) :
    ∀ᶠ p in 𝓝 (x.val,(0 : Model n)),
      ((D.patch x).switch i j).map (S.view x i p) = S.view x j p := by
  have hv : (D.patch x).Valid (S.F (x.val,0)) := (S.good x).valid _ (D.picked x)
  filter_upwards [S.smooth.continuous.continuousAt.eventually hv.near] with p hp
  exact hp.change_read i j

/-- The patch chosen at x agrees near each nearby center y with the
patch at y, on every label available at y. The derivative used in Good
is held fixed at its value at x. -/
theorem view_agrees (x : Disk k) :
    ∀ᶠ y in 𝓝 x, ∀ i, y ∈ interior (b.L i) →
      ∀ᶠ p : Disk k × Model n in 𝓝 (y,0),
        S.view x i (p.1.val,p.2) = S.view y i (p.1.val,p.2) := by
  let J := fderiv ℝ (fun z => S.F (x.val,z)) 0
  have hs : Continuous (fun p : Disk k × Model n => S.F (p.1.val,p.2)) :=
    S.smooth.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have ht : Tendsto (fun y : Disk k => (S.F (y.val,0),J))
      (𝓝 x) (𝓝 (S.F (x.val,0),J)) :=
    ((hs.comp (continuous_id.prodMk continuous_const)).prodMk continuous_const).tendsto x
  filter_upwards [ht.eventually (S.good x).near,D.near_pick x,b.near x] with y hg hp hb
  intro i hi
  have h := hg.agree (D.pick x) (D.pick y) (D.picked x) hp
  filter_upwards [(hs.tendsto (y,0)).eventually h,continuousAt_fst.eventually (b.near y)]
    with p ha hq
  exact (ha (b.tighter hb (b.tighter hq (S.allowed _ _))) i (hb i (interior_subset hi))).1

end Sheet
end FiniteDirect.Recovery
