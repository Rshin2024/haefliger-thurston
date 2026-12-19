import ThinInternalOrdinary
import ThinInternalDerivatives

/-!
# Action on the joint parameter and spatial extensions of smooth arrays
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal
open Rapid Filter Metric Set AffinePlot Placement.Linear
open scoped ContDiff

variable {I E T D P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {A : I → ℝ} {F : I → Spatial E} {a : Weight I} {w v : Witness a}
  {φ : I → Spatial (D × P)} {n : ℕ}

lemma Cost.forward (h : Cost A F) {R : ℝ} (hr : 0 ≤ R) :
    Jets A (fun _ => closedBall (0:E) R) (fun i => ⇑(F i).perm) := by
  refine ⟨fun i => (F i).smooth,?_⟩
  intro n
  obtain ⟨c,_,hc,_,he,_⟩ := h R hr n
  refine ⟨c,hc,?_⟩
  intro i x hx k hk
  rw [← norm_iteratedFDeriv_fderiv]
  exact he i x hx k hk

lemma Cost.inverse (h : Cost A F) {R : ℝ} (hr : 0 ≤ R) :
    Jets A (fun i => (F i).perm '' closedBall (0:E) R) (fun i => ⇑(F i).perm.symm) := by
  refine ⟨fun i => (F i).inverse,?_⟩
  intro n
  obtain ⟨_,c,_,hc,_,he⟩ := h R hr n
  refine ⟨c,hc,?_⟩
  rintro i _ ⟨x,hx,rfl⟩ k hk
  rw [← norm_iteratedFDeriv_fderiv]
  exact he i x hx k hk

lemma cost_from_jets (f : ∀ R : ℝ, 0 ≤ R →
    Jets A (fun _ => closedBall (0:E) R) (fun i => ⇑(F i).perm))
    (g : ∀ R : ℝ, 0 ≤ R →
      Jets A (fun i => (F i).perm '' closedBall (0:E) R) (fun i => ⇑(F i).perm.symm)) :
    Cost A F := by
  intro R hr n
  obtain ⟨c,hc,hf⟩ := (f R hr).derivative n
  obtain ⟨d,hd,hg⟩ := (g R hr).derivative n
  exact ⟨_,_,hc,hd,hf,fun i x hx => hg i _ ⟨x,hx,rfl⟩⟩

def Spatial.joint (T : Type) [NormedAddCommGroup T] [NormedSpace ℝ T] (f : Spatial E) :
    Spatial (T × E) where
  perm := (Equiv.refl T).prodCongr f.perm
  smooth := contDiff_fst.prodMk (f.smooth.comp contDiff_snd)
  inverse := contDiff_fst.prodMk (f.inverse.comp contDiff_snd)

theorem Cost.joint (h : Cost A F) (ha : ∀ i, 0 ≤ A i) (T : Type)
    [NormedAddCommGroup T] [NormedSpace ℝ T] :
    Cost A (fun i => (F i).joint T) := by
  apply cost_from_jets
  · intro R hr
    let U : I → Set (T × E) := fun _ => closedBall 0 R
    exact (Jets.linear A U (ContinuousLinearMap.fst ℝ T E)).pair
      ((h.forward hr).comp (Jets.linear A U (ContinuousLinearMap.snd ℝ T E)) ha
        (fun _ x hx => mem_closedBall_zero_iff.mpr
          ((norm_snd_le x).trans (mem_closedBall_zero_iff.mp hx)))) ha
  intro R hr
  let U : I → Set (T × E) := fun i => ((F i).joint T).perm '' closedBall 0 R
  apply (Jets.linear A U (ContinuousLinearMap.fst ℝ T E)).pair
    ((h.inverse hr).comp (Jets.linear A U (ContinuousLinearMap.snd ℝ T E)) ha _) ha
  rintro i _ ⟨x,hx,rfl⟩
  exact ⟨x.2,mem_closedBall_zero_iff.mpr ((norm_snd_le x).trans (mem_closedBall_zero_iff.mp hx)),rfl⟩

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] {x : I → Plot (D × P) n}

lemma plot_change_varying (h : Cost w.val φ) (hx : PlotOver w x) :
    Varying w (fun i t => (φ i).action ((x i).val t)) := by
  obtain ⟨R,G,hr,hG,hf,he⟩ := hx.global
  have hb (i : I) : Fixes (closedBall 0 (max 2 R)) (G i) := by
    apply fixes_le (hf i).2
    intro z hz
    rw [mem_closedBall_zero_iff,Prod.norm_def]
    exact max_le_max (mem_closedBall_zero_iff.mp hz.1)
      (mem_closedBall_zero_iff.mp (box_ball (w.nonneg i) hr hz.2))
  let ψ := fun i => (φ i).joint (Param n)
  have hd : Decays w.val (rechart ψ G) :=
    (h.joint w.nonneg (Param n)).decay hG.1 (hr.trans (le_max_right ..)) hb
  have hm : Field w (fun i => move (rechart ψ G i)) :=
    ⟨fun _ => smooth_move _,hd⟩
  refine ⟨_,hm.post (ContinuousLinearMap.snd ℝ (Param n) (D × P)),?_⟩
  filter_upwards [he] with i hi
  intro t z
  change (φ i).perm (G i • (t.val,(φ i).perm.symm z)).2 - z =
    (φ i).perm (act ((x i).val t) ((φ i).perm.symm z)) - z
  rw [hi]
  rfl

lemma plot_change (h : Cost w.val φ) (hv : v.val ≤ w.val) (hb : Boxes w v φ)
    (hx : PlotOver w x) : PlotOver v (fun i => (φ i).plot (x i)) := by
  obtain ⟨R,hr,hR⟩ := hx.supports
  obtain ⟨S,hs,hS⟩ := hb R hr
  have h₀ : Varying w (fun i => ((φ i).plot (x i)).val) := plot_change_varying h hx
  apply plot_from_tail (x:=fun i => (φ i).plot (x i)) (w:=v) (Extension.relax h₀ hv) hs
  filter_upwards [hS] with i hi
  exact fun t => (φ i).fixes (hR i t) hi

def Motion.simplices (h : Motion a φ) : Model.Map (family a D P) (family a D P) where
  f x := ⟨fun i => (φ i).plot (x.val i),by
    obtain ⟨w,hw⟩ := x.property
    obtain ⟨v,hv,e⟩ := h.adapt w
    exact ⟨v,plot_change (h.cost.raise w.nonneg w.faster.eventually_le) hv e hw⟩⟩
  based _ := Simplex.ext (fun i => (φ i).plot_base)
  pull _ _ := Simplex.ext (fun i => (φ i).plot_pull _ _)

end HaefligerThurston.ThinArray.Internal
