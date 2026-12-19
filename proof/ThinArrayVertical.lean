import ThinArrayIdentify
import ThinArrayLattice

/-!
# The integral vertical comparison for an anisotropic compact box

The large group consists of rapid smooth maps on the whole ambient
space. The compact normal subgroup requires the thin support condition.
Through degree two all lower vanishing and cutoff hypotheses are
verified here. In higher degrees only lower compact homology is used.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Tail Tail.Bar

variable {G H : Type} [Group G] [Group H] {p n : ℕ}

theorem transfer_vanishing (e : G ≃* H) (h : Vanishes G p) : Vanishes H p := by
  intro k hk hk' z hz dz
  obtain ⟨w,hw,h₀⟩ := h k hk hk' _ (push_grade e.symm.toMonoidHom hz)
    (by rw [← push_diff,dz,map_zero])
  have he : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id H := by
    apply MonoidHom.ext
    exact fun x => e.apply_symm_apply x
  exact ⟨_,push_grade e.toMonoidHom hw,by rw [← push_diff,h₀,push_comp,he,push_id]⟩

variable {I J D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] {a : Weight I}

theorem thin_vanishing (h : Vanishes (tails a D P) p) :
    Vanishes (thinRegion a D P).mark p :=
  transfer_vanishing (compactEquiv a D P) h

theorem thin_comparison (hp : 0 < p) (h : Vanishes (tails a D P) p) (hn : n ≤ p) :
    Function.Bijective (Discrete.inclusion (thinRegion a D P).mark n) :=
  Discrete.inclusion_bijective _ hp ((vanishes_iff _ _).mp (thin_vanishing h))
    (thin_cuttable a D P).cutoff hn

theorem thin_compact (hp : 0 < p) (h : Vanishes (tails a D P) p) (hn : n < p) :
    Subsingleton (Homology (Discrete.compact (thinRegion a D P).mark) n) :=
  Discrete.compact_vanishes _ hp ((vanishes_iff _ _).mp (thin_vanishing h)) hn

theorem thin_selected (hp : 0 < p) (h : Vanishes (tails a D P) p)
    {S : J → I → Set (D × P)} (hs : Selected (thinRegion a D P) S)
    (j : J) (hn : n ≤ p) :
    Subsingleton (Homology (Discrete.selected (thinRegion a D P).mark
      (fun j => (exterior a (S j)).mark)) n) :=
  hs.vanishing hp (thin_vanishing h) j hn

theorem comparison_two (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] (hn : n ≤ 2) :
    Function.Bijective (Discrete.inclusion (thinRegion a D P).mark n) :=
  thin_comparison (by decide : 0 < 2) (vanishes_two a D P) hn

theorem compact_one (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    Subsingleton (Homology (Discrete.compact (thinRegion a D P).mark) 1) :=
  thin_compact (by decide : 0 < 2) (vanishes_two a D P) (by decide)

end HaefligerThurston.ThinArray
