import PathsPiecesCancel

/-!
# Recombination of the signed matching classes

Only finite additivity is used, on masks of the simultaneous source
cycle. No sum over edges of an infinite diagram is taken in homology.
-/

noncomputable section
namespace HaefligerThurston.Paths.Batch.Scale
open Fourier Fourier.Tower Smooth Sheets Filter
open Fourier.Vertical (Pattern Screen)
open Collapse (Slice)
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  {B : Batch τ L t R m a I} (s : B.Scale)
variable {G : Type} [AddCommGroup G] {p : ℕ} (g : B.Good r)
  (φ₀ : (s.V 0).H p →+ G) (φ₁ : (s.V 1).H p →+ G)

def Matched :=
  ∀ (j : Color ι Q.d m) [_w : Nonempty (B.Lane j)] (x : startRank j=1)
    (y : finishRank j=0) (z : (s.V 1).cycles p),
    ∃ u : (s.V 0).cycles p, u.val=s.transmit g j x y z.val ∧
      φ₀ ((s.V 0).cls p u) =
        φ₁ ((s.sliceMask 1 (Set.range (B.fromLane j))).map p ((s.V 1).cls p z))

def NoMarked :=
  ∀ (z : (s.V 1).cycles p) S, S ⊆ B.markedEdges → (s.maskFamily 1 φ₁ z).value S=0

theorem cancel [Fintype (Color ι Q.d m)] (h : s.NoMarked φ₁) (z : (s.V 1).cycles p) :
    (∑ j, signed j • φ₁ ((s.sliceMask 1 (Set.range (B.fromLane j))).map p
      ((s.V 1).cls p z)))=0 := by
  have a := B.full_cancellation (s.maskFamily 1 φ₁ z) (h z)
  simp_rw [s.maskFamily_height,s.maskFamily_at] at a
  exact a

lemma mask_absent (j : Color ι Q.d m) (z : (s.V 1).cycles p)
    (a : ∀ i : B.Lane j, B.height (B.fromLane j i)≠1) :
    (s.sliceMask 1 (Set.range (B.fromLane j))).map p ((s.V 1).cls p z) = 0 := by
  rw [Assembly.ChainMap.map_cls]
  suffices (s.sliceMask 1 (Set.range (B.fromLane j))).cyc p z=0 by rw [this,map_zero]
  apply Subtype.ext
  funext i
  change (s.sliceMask 1 _).f z.val i=0
  rw [s.mask_at]
  apply ite_eq_right
  rintro ⟨v,e⟩
  exact a v ((congrArg B.height e).trans i.property)

theorem each_lane (h : s.Matched g φ₀ φ₁) (z : (s.V 1).cycles p) (j : Color ι Q.d m) :
    ∃ u : (s.V 0).cycles p,
      u.val = Collapse.take B.height 0 (B.actLane (s.operate g) j
        (Collapse.put B.height 1 z.val)) ∧
      φ₀ ((s.V 0).cls p u) =
        φ₁ ((s.sliceMask 1 (Set.range (B.fromLane j))).map p ((s.V 1).cls p z)) := by
  by_cases a : ∃ i : B.Lane j, B.height (B.fromLane j i)=1
  · obtain ⟨i,hi⟩ := a
    let _ : Nonempty (B.Lane j) := ⟨i⟩
    have x : startRank j=1 := (B.source_height j i).symm.trans hi
    have y : finishRank j=0 := by have := B.rank_gain j i;omega
    rw [s.transmit_eq g j x y,Collapse.take_put,Collapse.take_put]
    exact h j x y z
  have v : ∀ i : B.Lane j, B.height (B.fromLane j i)≠1 := fun i e => a ⟨i,e⟩
  rw [B.actLane_zero _ _ _ (fun i => Collapse.put_else _ _ _ (v i)),map_zero,
    s.mask_absent j z v,map_zero]
  exact ⟨0,rfl,by rw [map_zero,map_zero]⟩

lemma diagonal_zero (z : Sections 1 ι B.height) :
    Collapse.take B.height 0 (B.diagonalPart (Collapse.put B.height 1 z))=0 := by
  funext i
  change sign _ (B.height i.val)
    ((FiniteSlot.model (Space ι)).d (Collapse.put B.height 1 z i.val))=0
  rw [Collapse.put_else _ _ _ (by rw [i.property];decide),map_zero,map_zero]

theorem matched_edges (h : s.Matched g φ₀ φ₁) (a : s.NoMarked φ₁) :
    Collapse.Edges B.height s.V p (s.totalStep g) φ₀ := by
  let _ := Fintype.ofFinite (Color ι Q.d m)
  intro z
  choose u b w using s.each_lane g φ₀ φ₁ h z
  refine ⟨∑ j, signed j • u j,?_,?_⟩
  · rw [totalStep,B.physical_sum,map_add,diagonal_zero,zero_add,map_sum]
    change ((s.V 0).cycles p).subtype (∑ j, signed j • u j)=_
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_zsmul,map_zsmul,←b];rfl
  rw [map_sum,map_sum]
  simp_rw [map_zsmul,w]
  exact s.cancel φ₁ a z

end HaefligerThurston.Paths.Batch.Scale
