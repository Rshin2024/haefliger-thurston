import PlaceTailPlot

/-!
# Smoothness and rapidity of the complete packed family

Tail packing is jointly smooth in every parameter. The discarded slots
give a finite product of ordinary smooth corrections, supported on just
finitely many outer rows. Combining the two retains joint rapidity.
-/

noncomputable section
namespace HaefligerThurston.Placement.Plan
open Rapid AffinePlot Set Metric Filter Real Assembly
open ThinArray (Weight Witness Simplex PlotOver Joint Vertical Covers Varying Extension)

variable {I S D P E F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {B : Plan I S} {a : Weight I} {w : Witness a}
  {b : Weight S} {v : Witness b} {n : ℕ} {K : ℝ}

lemma varying_linear (e : E ≃L[ℝ] F) {p : S → Point n → Diff E} (h : Varying v p) :
    Varying v (fun s t => linearChange e (p s t)) := by
  obtain ⟨u,hu,hp⟩ := h
  let L := (ContinuousLinearMap.id ℝ (Param n)).prodMap e.symm.toContinuousLinearMap
  refine ⟨_,(hu.pre L).post e.toContinuousLinearMap,?_⟩
  filter_upwards [hp] with s hs
  intro t x
  change e (u s (t.val,e.symm x)) = move (linearChange e (p s t)) x
  rw [hs,linear_move]
  rfl

lemma varying_congr {p q : S → Point n → Diff E} (h : Varying v p) (he : p =ᶠ[cofinite] q) :
    Varying v q :=
  Extension.congr h (he.mono (fun _ h => by dsimp only;rw [h]))

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]

lemma outer_unchanged (hK : 1 ≤ K) (p : Point n → B.source D P K) {V : Set I}
    (hv : V ∈ cofinite) :
    ∀ᶠ s in cofinite, ∀ t, B.gather hK (B.select (p t) V) s = B.gather hK (p t) s := by
  have hf : Vᶜ.Finite := hv
  filter_upwards [(hf.image B.owner).compl_mem_cofinite] with s hs
  intro t
  apply gather_row
  intro i hi
  have e : i ∈ V := Classical.byContradiction (fun e => hs ⟨i,e,hi⟩)
  exact ThinArray.cut_mem _ e

lemma packed_admits (hB : B.Suitable a) (hK : 1 ≤ K)
    {p : Point n → B.source D P K} {x : I → Plot (Space D P) n}
    (hx : PlotOver w x) (ep : ∀ t i, (p t).val i = (x i).val t) (s : S) :
    Admits (fun t => B.gather hK (p t) s) := by
  obtain ⟨q,V,⟨G,_,hG⟩,hv,he⟩ := tail_plot hB hK p hx ep
  let y := fun t => B.select (p t) Vᶜ
  have hp (i) : Admits (fun t => (p t).val i) := by
    simp_rw [ep]
    exact (x i).smooth
  have hy : Admits (fun t => B.gather hK (y t) s) := by
    apply admissible_finite hK Vᶜ (show Vᶜ.Finite from hv) y (admissible_selection p hp _) _ s
    intro i hi t
    exact ThinArray.cut_out _ hi
  have e (t) : B.gather hK (p t) s = q s t.val * B.gather hK (y t) s := by
    have k := congrArg (fun z => B.gather hK z s) (split_select (p t) V)
    rw [map_mul,Pi.mul_apply,he] at k
    exact k.symm
  simp_rw [e]
  exact Stairs.admits_product (hG s).admits hy

lemma packed_varying (hB : B.Suitable a) (hK : 1 ≤ K) (e : v.val = B.L)
    {p : Point n → B.source D P K} {x : I → Plot (Space D P) n}
    (hx : PlotOver w x) (ep : ∀ t i, (p t).val i = (x i).val t) :
    Varying v (fun s t => B.gather hK (p t) s) := by
  obtain ⟨q,V,hq,hv,he⟩ := tail_plot hB hK p hx ep
  have hq' : Joint v.val q := by rw [e]; exact hq
  apply varying_congr (hq'.varying (n:=n))
  filter_upwards [outer_unchanged hK p hv] with s hs
  funext t
  exact (congrFun (he t).symm s).trans (hs t)

end HaefligerThurston.Placement.Plan
