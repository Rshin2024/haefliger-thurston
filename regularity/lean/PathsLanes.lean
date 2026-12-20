import PathsPiecesPaste
import FullSlotGrade

/-! The physical differential as a finite sum of unsigned matching
operators multiplied by their common signed integer coefficients. -/

noncomputable section
namespace HaefligerThurston.Paths.Batch
open Fourier Fourier.Tower Smooth Sheets Filter
open Fourier.Vertical (Pattern Screen)
open Collapse (Slice)
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  (B : Batch τ L t R m a I)
open Assembly

def diagonalPart : B.physicalArray →+ B.physicalArray :=
  Assembly.coord fun q => (sign _ (B.height q)).comp (FiniteSlot.model (Space ι)).d

variable (f : B.Event → Part ι →+ Part ι) (j : Color ι Q.d m)

def actLane : B.physicalArray →+ B.physicalArray where
  toFun z d := ∑ e ∈ (B.incoming d).filter (B.color · = j), f e (z (B.src e))
  map_zero' := by funext;simp
  map_add' _ _ := by funext;simp [Finset.sum_add_distrib]

lemma actLane_at (z : B.physicalArray) (i : B.Lane j) :
    B.actLane f j z (B.toLane j i) = f i.val (z (B.fromLane j i)) := by
  change (∑ e ∈ (B.incoming _).filter (B.color · = j), f e (z (B.src e))) = _
  have hi : i.val ∈ (B.incoming (B.toLane j i)).filter (B.color · = j) :=
    Finset.mem_filter.mpr ⟨B.mem_incoming.mpr rfl,i.property⟩
  rw [Finset.sum_eq_single_of_mem i.val hi]
  · rfl
  intro e he ne
  obtain ⟨v,c⟩ := Finset.mem_filter.mp he
  have q : (⟨e,c⟩ : B.Lane j)=i := B.toLane_inj j (B.mem_incoming.mp v)
  exact False.elim (ne (congrArg Subtype.val q))

lemma actLane_else (z : B.physicalArray) {d : B.Station}
    (e : d∉Set.range (B.toLane j)) : B.actLane f j z d=0 := by
  apply Finset.sum_eq_zero
  intro u hu
  obtain ⟨v,b⟩ := Finset.mem_filter.mp hu
  exact False.elim (e ⟨⟨u,b⟩,B.mem_incoming.mp v⟩)

lemma actLane_zero (z : B.physicalArray)
    (a : ∀ i : B.Lane j, z (B.fromLane j i)=0) : B.actLane f j z=0 := by
  funext d
  by_cases b : d∈Set.range (B.toLane j)
  · obtain ⟨i,rfl⟩ := b
    rw [B.actLane_at,a,map_zero];rfl
  exact B.actLane_else _ _ _ b

theorem physical_sum [Fintype (Color ι Q.d m)] (z : B.physicalArray) :
    B.physicalStep f z = B.diagonalPart z + ∑ j, signed j • B.actLane f j z := by
  funext d
  rw [Pi.add_apply,Finset.sum_apply]
  change B.diagonalPart z d +
    (∑ e ∈ B.incoming d, B.amount e • f e (z (B.src e))) = _
  congr 1
  rw [← Finset.sum_fiberwise (B.incoming d) B.color]
  apply Finset.sum_congr rfl
  intro j _
  rw [Pi.smul_apply]
  change _ = signed j • ∑ e ∈ (B.incoming d).filter (B.color · = j), f e (z (B.src e))
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [show B.amount e=signed j from B.signed_lane j ⟨e,(Finset.mem_filter.mp he).2⟩]

end HaefligerThurston.Paths.Batch
