import FiniteDirect.Order
import FiniteDirect.FoldBlend
import FiniteDirect.FoldPull
import FiniteDirect.FoldAffine
import FiniteDirect.StripMovie

/-! Reading the deformation on arbitrary affine simplices of the prism,
with strict face and side identities. The auxiliary deformation is smooth
and therefore supplies a graph of every prescribed finite order. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Box.Fold
open Plaque Filter Set FiniteOrderTools Strip
open scoped ContDiff Topology unitInterval

variable {N k m j n : ℕ} {r : Fin n} {lo hi ε : ℝ} {R : Region n}

def post (v : V m → V k) (p : Spot n m) : Spot n k := (stdSimplex.map v p.1,p.2)

omit [FiniteDirect.Regularity] in
lemma post_cont (v : V m → V k) : Continuous (post (n := n) v) :=
  ((stdSimplex.continuous_map v).comp continuous_fst).prodMk continuous_snd

lemma tracks_pull (v : V m → V k) (u : Germ R k) : Tracks (pull v u) u (post v) := by
  intro p hp
  exact Matches.congr_left
    (T := restrictData v (rep u)) (F := post v) (Eventually.of_forall fun _ => Iff.rfl)
    (rep_pull v u p.1 p.2 hp)

def affineSpot (v : V m → AffinePlot.Point k) (p : Spot n m) : Spot n k :=
  (AffinePlot.bary v p.1,p.2)

omit [FiniteDirect.Regularity] in
lemma affineSpot_cont (v : V m → AffinePlot.Point k) : Continuous (affineSpot (n := n) v) :=
  ((affineContinuous v).comp continuous_fst).prodMk continuous_snd

lemma tracks_affine (v : V m → AffinePlot.Point k) (u : Germ R k) :
    Tracks ((affine R).read v u) u (affineSpot v) := by
  intro p hp
  exact Matches.congr_left (T := affineData v (rep u)) (F := affineSpot v)
    (Eventually.of_forall fun _ => Iff.rfl) (rep_affine v u p.1 p.2 hp)

abbrev Mark (m k : ℕ) := V m → V k × Bool

def bit (v : Mark m k) (j : V m) : Fin 2 := if (v j).2 then 0 else 1

def clock (v : Mark m k) (t : Δ m) : I := by
  let a := stdSimplex.map (bit v) t
  refine ⟨a.val 0,a.property.1 0,?_⟩
  exact (Finset.single_le_sum (f := a.val) (fun j _ => a.property.1 j)
    (Finset.mem_univ 0)).trans_eq a.property.2

def constant (k : ℕ) (b : Bool) : Mark k k := fun i => (i,b)

omit [FiniteDirect.Regularity] in
lemma clock_false (t : Δ k) : clock (constant k false) t = 0 := by
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ (bit (constant k false)) t.val 0 = (0:ℝ)
  simp [FunOnFinite.linearMap_apply_apply,bit,constant]

omit [FiniteDirect.Regularity] in
lemma clock_true (t : Δ k) : clock (constant k true) t = 1 := by
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ (bit (constant k true)) t.val 0 = (1:ℝ)
  simp [FunOnFinite.linearMap_apply_apply,bit,constant,t.property.2]

omit [FiniteDirect.Regularity] in
lemma clock_comp (v : Mark m k) (w : V j → V m) (t : Δ j) :
    clock v (stdSimplex.map w t) = clock (v ∘ w) t := by
  apply Subtype.ext
  change (stdSimplex.map (bit v) (stdSimplex.map w t)).val 0 = _
  rw [stdSimplex.map_comp_apply]
  rfl

variable (W : Walls N r lo hi) (S : Stair N ε)

def prism (v : Mark m k) : Graph n m k where
  map p := bend W S (stdSimplex.map (Prod.fst ∘ v) p.1) (clock v p.1) p.2
  raw p := blend W S (FunOnFinite.linearMap ℝ ℝ (Prod.fst ∘ v) p.1)
    (FunOnFinite.linearMap ℝ ℝ (bit v) p.1 0) p.2
  smooth := by
    refine (blend_smooth W S ?_ ?_ contDiff_snd).of_le (by simp)
    · exact ((FunOnFinite.linearMap ℝ ℝ (Prod.fst ∘ v)).toContinuousLinearMap.contDiff.comp
        contDiff_fst)
    exact (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).contDiff.comp
      ((FunOnFinite.linearMap ℝ ℝ (bit v)).toContinuousLinearMap.contDiff.comp contDiff_fst)
  law _ := rfl

lemma prism_comp (v : Mark m k) (w : V j → V m) :
    (prism W S v).total ∘ (post w) = (prism W S (v ∘ w)).total := by
  funext p
  refine Prod.ext ?_ rfl
  change bend W S (stdSimplex.map (Prod.fst ∘ v) (stdSimplex.map w p.1))
    (clock v (stdSimplex.map w p.1)) p.2 = _
  rw [stdSimplex.map_comp_apply,clock_comp]
  rfl

lemma prism_side (v : Mark m k) (i : Fin (k+2)) :
    (prism W S (sideMap i ∘ v)).total = post i.succAbove ∘ (prism W S v).total := by
  funext p
  refine Prod.ext ?_ rfl
  change bend W S (stdSimplex.map (i.succAbove ∘ (Prod.fst ∘ v)) p.1) (clock v p.1) p.2 =
    stdSimplex.map i.succAbove (bend W S (stdSimplex.map (Prod.fst ∘ v) p.1) (clock v p.1) p.2)
  rw [← stdSimplex.map_comp_apply,bend_insert]

lemma prism_false (k : ℕ) : (prism W S (constant k false)).total = id := by
  funext p
  refine Prod.ext ?_ rfl
  change bend W S (stdSimplex.map id p.1) (clock (constant k false) p.1) p.2 = p.1
  rw [stdSimplex.map_id_apply,clock_false,bend_zero]

lemma prism_true (p : Spot n k) :
    (prism W S (constant k true)).map p = bend W S p.1 1 p.2 := by
  change bend W S (stdSimplex.map id p.1) (clock (constant k true) p.1) p.2 = _
  rw [stdSimplex.map_id_apply,clock_true]

lemma prism_slope (hε : 0 < ε) (v : Mark m k) (p : Spot n m) :
    ‖(prism W S v).slope p‖ ≤ (∑ a, ‖fderiv ℝ (W.gate a) p.2‖) * (2*ε) :=
  spatial_bound W S hε (stdSimplex.map (Prod.fst ∘ v) p.1) (clock v p.1) p.2

end FiniteTransport.Box.Fold
