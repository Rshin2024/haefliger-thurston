import PathsLanes

/-!
# A matching preserves the actual total degree

The source restriction, genuine measured actor and target extension
are taken on the same lane. The proof allows any admissible input
to that lane, including a later choice of vertical primitive.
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
open Collapse (take put total)
variable (g : B.Good r)
variable (j : Color ι Q.d m) {h k : ℕ} (x : startRank j=h) (y : finishRank j=k)

def transmit [Nonempty (B.Lane j)] :
    Sections h ι B.height →+ Sections k ι B.height :=
  (s.writeMap j y).f.comp ((s.laneActor g j).along.comp (s.readLane j x).f)

lemma transmit_grade [Nonempty (B.Lane j)] {z : Sections h ι B.height}
    (a : z ∈ (s.V h).chain n) :
    s.transmit g j x y z ∈ (s.V k).chain (degree j+n) :=
  (s.writeMap j y).grade _ _ ((s.laneActor g j).along_signed ((s.readLane j x).grade _ _ a))

lemma transmit_hit [Nonempty (B.Lane j)] (z : Sections h ι B.height) (i : B.Lane j) :
    s.transmit g j x y z ⟨B.toLane j i,(B.target_height j i).trans y⟩ =
      (s.operate g i.val) (z ⟨B.fromLane j i,(B.source_height j i).trans x⟩) := by
  rw [transmit,AddMonoidHom.comp_apply,s.write_hit,s.operate_lane]
  rfl

lemma transmit_miss [Nonempty (B.Lane j)] (z : Sections h ι B.height)
    {d : Slice B.height k} (e : d.val ∉ Set.range (B.toLane j)) :
    s.transmit g j x y z d=0 :=
  s.write_miss j y _ e

lemma transmit_eq [Nonempty (B.Lane j)] (z : B.physicalArray) :
    B.actLane (s.operate g) j z =
      Collapse.put B.height k (s.transmit g j x y (Collapse.take B.height h z)) := by
  funext d
  by_cases a : d∈Set.range (B.toLane j)
  · obtain ⟨i,rfl⟩ := a
    rw [B.actLane_at,Collapse.put_at _ _ _ ((B.target_height j i).trans y),s.transmit_hit];rfl
  rw [B.actLane_else _ _ _ a]
  by_cases e : B.height d=k
  · rw [Collapse.put_at _ _ _ e,s.transmit_miss g j x y _ (d:=⟨d,e⟩) a]
  rw [Collapse.put_else _ _ _ e]

theorem lane_down {z : B.physicalArray} (a : z ∈ total B.height s.V (n+1)) :
    B.actLane (s.operate g) j z ∈ total B.height s.V n := by
  by_cases u : Nonempty (B.Lane j)
  · by_cases v : startRank j≤n+1
    · have d := B.rank_gain_nonempty j
      have q : finishRank j≤n := by omega
      rw [s.transmit_eq g j rfl rfl]
      apply Collapse.put_mem B.height s.V q
      rw [show n-finishRank j=degree j+(n+1-startRank j) by omega]
      exact s.transmit_grade g j rfl rfl (a.2 _)
    rw [B.actLane_zero _ _ _ (fun i => a.1 (B.fromLane j i)
      ((lt_of_not_ge v).trans_eq (B.source_height j i).symm))]
    exact AddSubgroup.zero_mem _
  rw [B.actLane_zero _ _ _ (fun i => False.elim (u ⟨i⟩))]
  exact AddSubgroup.zero_mem _

end HaefligerThurston.Paths.Batch.Scale
