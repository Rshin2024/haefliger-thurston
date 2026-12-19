import ShiftLinear
import FactorRealTransport
import RapidFactors

/-!
# Smooth two-shift packing in every finite dimension at least two

The chart uses a compactly supported compression, affine on a
neighborhood of the source. No linear structure on the norm ball is
needed. All maps are actual elements of the ambient smooth group.
-/

noncomputable section
namespace HaefligerThurston.Shifts
open Set Metric
open HaefligerThurston.Rapid HaefligerThurston.Slots
open scoped ContDiff

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def Isotopic (g : Diff E) : Prop := ∃ (p : ℝ → Diff E) (r : ℝ), Isotopy g p r

lemma Isotopy.linear {g : Diff E} {p : ℝ → Diff E} {r : ℝ}
    (h : Isotopy g p r) (e : E ≃L[ℝ] V) :
    Isotopy (linearChange e g) (fun t => linearChange e (p t))
      (‖e.toContinuousLinearMap‖ * r) where
  start t ht := by rw [h.start _ ht,map_one]
  finish t ht := by rw [h.finish _ ht]
  inside t := linear_inside e _ (h.inside t) (linear_region e r)
  forward := e.contDiff.comp
    (h.forward.comp (contDiff_fst.prodMk (e.symm.contDiff.comp contDiff_snd)))
  inverse := by
    simp only [← map_inv]
    exact e.contDiff.comp
      (h.inverse.comp (contDiff_fst.prodMk (e.symm.contDiff.comp contDiff_snd)))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

theorem charts_in_coordinates (e : (Plane × E) ≃L[ℝ] V)
    {D : Set V} (hd : IsCompact D) (hc : Convex ℝ D) :
    ∃ B : Layout (Diff V) V, B.region = D ∧ Charts B ∧
      Isotopic B.R ∧ Isotopic B.T ∧ Isotopic B.J ∧
      ∃ (c : V) (t : ℝ) (U : Set V), 0 < t ∧ t < 1 ∧ IsOpen U ∧ D ⊆ U ∧
        ∀ x ∈ U, B.J • x = c + t • (x-c) := by
  let S := e.symm ⁻¹' Product.target E
  have hs : IsOpen S := (Product.target_open E).preimage e.symm.continuous
  obtain ⟨v,hv⟩ := Product.target_nonempty E
  have hmem : e v ∈ S := by
    change e.symm (e v) ∈ Product.target E
    rw [e.symm_apply_apply]; exact hv
  obtain ⟨r,hr⟩ := hd.isBounded.subset_closedBall (0:V)
  obtain ⟨J,p,t,hi,ht,ht',hj,hform⟩ := compress_affine r (e v) (hs.mem_nhds hmem)
  have hu : D ⊆ ball (0:V) (r+1) := hr.trans (closedBall_subset_ball (by linarith))
  have hJ : MapsTo (e.symm ∘ act J) D (Product.target E) :=
    hj.mono_left (hu.trans ball_subset_closedBall)
  exact ⟨Product.grid e D J,rfl,Product.grid_charts hJ hd hc,
    ⟨_,_,(Product.lift_isotopy E R_isotopy).linear e⟩,
    ⟨_,_,(Product.lift_isotopy E T_isotopy).linear e⟩,⟨p,_,hi⟩,
    e v,t,ball (0:V) (r+1),ht,ht',isOpen_ball,hu,fun x hx => hform x (ball_subset_closedBall hx)⟩

theorem charts_of_dimension (hn : 2 ≤ Module.finrank ℝ V)
    {D : Set V} (hd : IsCompact D) (hc : Convex ℝ D) :
    ∃ B : Layout (Diff V) V, B.region = D ∧ Charts B ∧
      Isotopic B.R ∧ Isotopic B.T ∧ Isotopic B.J ∧
      ∃ (c : V) (t : ℝ) (U : Set V), 0 < t ∧ t < 1 ∧ IsOpen U ∧ D ⊆ U ∧
        ∀ x ∈ U, B.J • x = c + t • (x-c) := by
  let n := Module.finrank ℝ V
  let E := Fin (n-2) → ℝ
  have he : Module.finrank ℝ (Plane × E) = Module.finrank ℝ V := by
    unfold Plane E n
    rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_self,Module.finrank_pi,
      Fintype.card_fin]
    omega
  exact charts_in_coordinates (ContinuousLinearEquiv.ofFinrankEq he) hd hc

theorem box_of_dimension (hn : 2 ≤ Module.finrank ℝ V) (b : ℕ) :
    ∃ B : Box (scale V) V, B.small = arrays (closedBall (0:V) b) := by
  obtain ⟨W⟩ := Factor.Concrete.splitting V
  obtain ⟨R,hR,hf⟩ := grid_factors W b
  obtain ⟨L,hL,hc,_⟩ := charts_of_dimension hn
    (isCompact_closedBall (0:V) (R:ℝ)) (convex_closedBall ..)
  have e : closedBall (0:V) b ⊆ L.region := by
    rw [hL]; exact closedBall_subset_closedBall (Nat.cast_le.mpr hR)
  rw [← hL] at hf
  exact ⟨hc.box e hf,rfl⟩

end HaefligerThurston.Shifts
