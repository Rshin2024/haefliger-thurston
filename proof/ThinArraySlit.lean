import ThinArraySeam

/-!
# Compact and selected marks for the periodic backgrounds

All seam centers and their prescribed translates lie outside the open
reserved box. Uniform separation follows from the smaller closed box
support of each compact class.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Tail Tail.Bar Real Metric Filter

variable {I J D Q P : Type} [NormedAddCommGroup D] [NormedAddCommGroup Q]
  [NormedAddCommGroup P] {a : Weight I} {p n : ℕ}
  {C : I → Set (Space D Q P × Space D Q P)}

def Guarded (C : I → Set (Space D Q P × Space D Q P)) :=
  ∀ i z v, (z,v) ∈ C i → 1 ≤ ‖z.2.1‖ ∧ 1 ≤ ‖(z+v).2.1‖

lemma outside_band {R : ℝ} {w : Witness a} {i : I} {x y : Space D Q P}
    (h : 1 ≤ ‖y.2.1‖) (e : dist x y < 1 - margin R) :
    x ∉ (band a D Q P).zone w R i := by
  intro hx
  rw [dist_comm,Prod.dist_eq,Prod.dist_eq] at e
  have he := (max_lt_iff.mp (max_lt_iff.mp e).2).1
  rw [dist_eq_norm] at he
  linarith [(band_zone.mp hx).2,norm_le_norm_sub_add y.2.1 x.2.1]

lemma Guarded.clear (h : Guarded C) (a : Weight I) : Clear (band a D Q P) C := by
  intro w R _
  refine ⟨1-margin R,sub_pos.mpr (margin_lt _),Eventually.of_forall ?_⟩
  intro i z v hz x hx
  obtain ⟨hu,hv⟩ := h i z v hz
  exact ⟨outside_band hu hx,outside_band hv (by rw [dist_add_right];exact hx)⟩

variable [NormedSpace ℝ D] [NormedSpace ℝ Q] [NormedSpace ℝ P]
  [FiniteDimensional ℝ D] [FiniteDimensional ℝ Q] [FiniteDimensional ℝ P]

abbrev compactBand (a : Weight I) (C : I → Set (Space D Q P × Space D Q P)) :=
  (band a D Q P).mark.subgroupOf (periodic a C)

abbrev exteriorOf (a : Weight I) (C : I → Set (Space D Q P × Space D Q P))
    (S : I → Set (Space D Q P)) :=
  (exterior a S).mark.subgroupOf (periodic a C)

theorem periodic_comparison (hc : Guarded C)
    (hp : 0 < p) (h : Vanishes (tails a D (Q × P)) p) (hn : n ≤ p) :
    Function.Bijective (Discrete.inclusion (compactBand a C) n) :=
  restrict_comparison (hc.clear a).mark_le (band_cuttable a D Q P).cutoff hp
    (band_vanishing h) hn

theorem periodic_selected (hc : Guarded C)
    (hp : 0 < p) (h : Vanishes (tails a D (Q × P)) p)
    {S : J → I → Set (Space D Q P)} (hs : Selected (band a D Q P) S) (j : J) (hn : n ≤ p) :
    Subsingleton (Homology (Discrete.selected (compactBand a C)
      (fun j => exteriorOf a C (S j))) n) :=
  restrict_selected (hc.clear a).mark_le hs.disjoint hp (band_vanishing h) j hn

theorem periodic_comparison_two (a : Weight I) (hc : Guarded C) (hn : n ≤ 2) :
    Function.Bijective (Discrete.inclusion (compactBand a C) n) :=
  periodic_comparison hc (by decide : 0 < 2) (vanishes_two a D (Q × P)) hn

theorem periodic_selected_two (a : Weight I) (hc : Guarded C)
    {S : J → I → Set (Space D Q P)} (hs : Selected (band a D Q P) S) (j : J) (hn : n ≤ 2) :
    Subsingleton (Homology (Discrete.selected (compactBand a C)
      (fun j => exteriorOf a C (S j))) n) :=
  periodic_selected hc (by decide : 0 < 2) (vanishes_two a D (Q × P)) hs j hn

end HaefligerThurston.ThinArray
