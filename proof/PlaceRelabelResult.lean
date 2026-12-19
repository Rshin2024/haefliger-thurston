import PlaceRelabelPaths

/-!
# Partial relabeling invariance of the actual placement maps

The target may contain unused positions. Their labels are extended
by the identity on plots, or zero on reduced chains. Source and
target may have different, comparably bounded weights.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear
open ThinArray AffinePlot

def Below (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (p : ℕ) : Prop := ∀ (I : Type) (a : Weight I), Lower a ℝ E p

theorem below_two (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Below E 2 := fun _ a => ThinArray.below_two a _ _

namespace Relabel.Parallel

variable {I J S F P : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {a : Weight I} {b : Weight J} {B : Plan I S} {C : Plan J S}
  {c : Weight S} {w : Witness c} {p : ℕ} {f : Relabel a b}
  (g : f.Parallel B C) (X : Numbered B) (Y : Numbered C)
  (hB : B.Suitable a) (hC : C.Suitable b)

include g X Y in
theorem ordinary (o : S) (low : Below (F × P) (p+1)) (x : (slots a ℝ (F × P)).Q.H (p+1)) :
    (ordinaryPacking hC o (low J b)).value ((f.projected ℝ (F × P)).map (p+1) x) =
      (ordinaryPacking hB o (low I a)).value x := by
  let h := g.schedule X Y hB hC
  let l := low _ (rowWeight a B.owner)
  obtain ⟨z,rfl⟩ := flatten_surjective B.owner x
  rw [project_comp]
  refine ((g.finish X Y hB hC).ordinary (direct_suitable h _) hC o l (low _ _) z).trans ?_
  refine Eq.trans ?_ ((g.start X Y hB hC).ordinary (direct_suitable h _) hB o l (low _ _) z).symm
  exact congrArg (fun k => k z) (ordinary_address h o l (fun _ => low _ _)).symm

include g X Y in
theorem simultaneous (ew : w.val = B.L) (ec : w.val = C.L)
    (hd : Assembly.Rates.Dominates B.D B.L) (low : Below (F × P) (p+1))
    (x : (slots a ℝ (F × P)).Q.H (p+1)) :
    (simultaneousPacking hC ec (low J b)).value ((f.projected ℝ (F × P)).map (p+1) x) =
      (simultaneousPacking hB ew (low I a)).value x := by
  let h := g.schedule X Y hB hC
  let l := low _ (rowWeight a B.owner)
  obtain ⟨z,rfl⟩ := flatten_surjective B.owner x
  rw [project_comp]
  refine ((g.finish X Y hB hC).simultaneous (direct_suitable h _) hC ew ec l (low _ _) z).trans ?_
  refine Eq.trans ?_ ((g.start X Y hB hC).simultaneous (direct_suitable h _) hB ew ew l
    (low _ _) z).symm
  exact congrArg (fun k => k z) (simultaneous_address h ew hd l (fun _ => low _ _)).symm

include g X Y in
theorem ordinary_two (o : S) (x : (slots a ℝ (F × P)).Q.H 2) :
    (ordinaryPacking hC o (below_two (F × P) J b)).value ((f.projected ℝ (F × P)).map 2 x) =
      (ordinaryPacking hB o (below_two (F × P) I a)).value x :=
  g.ordinary X Y hB hC o (below_two _) x

include g X Y in
theorem simultaneous_two (ew : w.val = B.L) (ec : w.val = C.L)
    (hd : Assembly.Rates.Dominates B.D B.L) (x : (slots a ℝ (F × P)).Q.H 2) :
    (simultaneousPacking hC ec (below_two (F × P) J b)).value
      ((f.projected ℝ (F × P)).map 2 x) =
        (simultaneousPacking hB ew (below_two (F × P) I a)).value x :=
  g.simultaneous X Y hB hC ew ec hd (below_two _) x

end Relabel.Parallel
end HaefligerThurston.Placement.Linear
