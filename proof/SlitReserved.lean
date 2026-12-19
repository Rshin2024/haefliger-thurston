import SlitFamily
import ThinArraySelected

/-!
# The reserved rectangular sheet for arbitrary physical directions

The seam neighborhoods are the same as those in the single-strip
model. The unmarked group here is exactly the subgroup of germs with
periodic displacements on the required translated collars.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.Reserved
open Rapid Set Filter Metric Real Tail Tail.Bar
open ThinArray.Sheet (E cuts slab Background Exterior)

variable {I D P Q J H K : Type} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {a : Weight I} {L : I → J → ℝ} {n p : ℕ}

def test (I D J P : Type) [Fintype J] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] : Test I (E D J P) (J → ℝ) where
  L _ := reserved D (J → ℝ) P
  bound := 1
  positive := zero_lt_one
  norm _ := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul]
    exact (norm_fst_le z.2).trans (norm_snd_le z)

def room (I D J P : Type) [Fintype J] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] : Shape I (E D J P) :=
  ⟨_,(test I D J P).band_admissible⟩

omit [DecidableEq J] in
lemma zone {w : Witness a} {R : ℝ} {i : I} {x : E D J P} :
    x ∈ ((room I D J P).solid a).zone w R i ↔ ‖x‖ ≤ R ∧ ‖x.2.1‖ ≤ margin R :=
  and_congr mem_closedBall_zero_iff ((test I D J P).band_iff i (w.val i) R x)

omit [DecidableEq J] in
lemma outside {w : Witness a} {R : ℝ} {i : I} {x y : E D J P}
    (h : 1 ≤ ‖y.2.1‖) (e : dist x y < 1 - margin R) :
    x ∉ ((room I D J P).solid a).zone w R i := by
  intro hx
  rw [dist_comm,Prod.dist_eq,Prod.dist_eq] at e
  have he := (max_lt_iff.mp (max_lt_iff.mp e).2).1
  rw [dist_eq_norm] at he
  linarith [(zone.mp hx).2,norm_le_norm_sub_add y.2.1 x.2.1]

theorem guarded (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] (hL : ∀ i j, 1 ≤ L i j) (a : Weight I) :
    Clear ((room I D J P).solid a) (cuts D P L) := by
  intro w R _
  refine ⟨1-margin R,sub_pos.mpr (margin_lt _),Eventually.of_forall ?_⟩
  intro i z v hz x hx
  obtain ⟨hu,hv⟩ := Sheet.guarded D P hL i z v hz
  exact ⟨outside hu hx,outside hv (by rw [dist_add_right];exact hx)⟩

omit [DecidableEq J] in
theorem inside (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] (hL : ∀ i j, 1 ≤ L i j) (a : Weight I) (f : K → J) :
    Selected ((room I D J P).solid a) (fun k i => slab D P (f k) (L i (f k))) := by
  intro w R _
  refine Eventually.of_forall (fun i z hz k => ?_)
  exact ((Sheet.coord_le z (f k)).trans (zone.mp hz).2).trans_lt ((margin_lt R).trans_le
    (hL i (f k)))

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q]
  [Nonempty H] (B : H → Coordinates I (E D J P) (ℝ × Q))

abbrev compact (B : H → Coordinates I (E D J P) (ℝ × Q)) (a : Weight I) (L : I → J → ℝ) :=
  (Family.mark B (room I D J P) a).subgroupOf (Background a D P L)

theorem comparison (hL : ∀ i j, 1 ≤ L i j) (hp : 0 < p) (h : Family.Low I Q p)
    (a : Weight I) (hn : n ≤ p) : Function.Bijective (Discrete.inclusion (compact B a L) n) :=
  Family.restricted B _ (guarded D P hL a).mark_le hp h hn

theorem selected (hL : ∀ i j, 1 ≤ L i j) (hp : 0 < p) (h : Family.Low I Q p)
    (a : Weight I) (f : K → J) (j : K) (hn : n ≤ p) :
    Subsingleton (Homology (Discrete.selected (compact B a L)
      (fun k => Exterior a D P L (f k))) n) :=
  Family.selected B _ (guarded D P hL a).mark_le (inside D P hL a f) j hp h hn

theorem comparison_two (hL : ∀ i j, 1 ≤ L i j) (a : Weight I) (hn : n ≤ 2) :
    Function.Bijective (Discrete.inclusion (compact B a L) n) :=
  comparison B hL (by decide : 0 < 2) (fun b => ThinArray.below_two b _ _) a hn

theorem selected_two (hL : ∀ i j, 1 ≤ L i j) (a : Weight I)
    (f : K → J) (j : K) (hn : n ≤ 2) :
    Subsingleton (Homology (Discrete.selected (compact B a L)
      (fun k => Exterior a D P L (f k))) n) :=
  selected B hL (by decide : 0 < 2) (fun b => ThinArray.below_two b _ _) a f j hn

end HaefligerThurston.ThinArray.Slit.Reserved
