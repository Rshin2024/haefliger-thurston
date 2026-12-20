import ReindexField

/-! Seam collars and the based observation of a reindexed family. -/
noncomputable section
namespace HaefligerThurston.Receipt
open Rapid Filter Real Set Metric ThinArray ThinArray.Slit
open scoped Classical ContDiff RealInnerProductSpace
open AffinePlot (Point last)
open Placement.Linear (Relabel)
variable {I J K E F : Type} {a : Weight I} {b : Weight J}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ}

namespace Reindex
variable (f : Reindex a b) {w : Witness a}

variable {f} {x x' : I → Point n → E → E} {y y' : J → Point n → E → E}
    [CompleteSpace E] {C : I → Set (E × E)} {D : J → Set (E × E)}
    {L : (seamed a C).Plot n}

lemma Sends.periodic (k : f.Sends x y)
    (e : ∀ i j, f.idx j = some i → D j ⊆ C i)
    (d : Represents (fun t => (L.val t).val) x)
    {p : Choice J n → ambient b E} (g : Represents p y) (t : Choice J n) :
    p t ∈ ThinArray.periodic b D := by
  obtain ⟨ε,hε,h⟩ := d.paired (C:=C) (fun t => (L.val t).property)
  apply (raw_periodic _).mpr
  refine ⟨ε,hε,?_⟩
  filter_upwards [f.transfer h,g t] with j a b
  intro z v hv q hq
  rw [b,b]
  cases r : f.idx j with
  | none => rw [k.miss r,k.miss r]
  | some i => rw [k.hit r];exact a i r _ _ _ (e i j r hv) _ hq

theorem Sends.realize (k : f.Sends x y)
    (e : ∀ i j, f.idx j = some i → D j ⊆ C i)
    (d : Represents (fun t => (L.val t).val) x)
    (l : ∀ j z, y j (last n) z = z) :
    ∃ M : (seamed b D).Plot n, Represents (fun t => (M.val t).val) y := by
  obtain ⟨w,u,h,h'⟩ := SmoothFamily.represents (p:=fun t => (L.val t).val) L.good
  have m : Extension w (fun i t z => x i t z - z) := by
    apply h'.congr
    filter_upwards [h.uniform d] with i a
    exact funext (fun t => funext (fun z => by rw [a t]))
  choose p hp using fun t => observe (v:=y) (k.rapid m) t
  have b : Represents p y := hp
  let M : (seamed _ D).Plot n := {
    val t := ⟨p t,k.periodic e d b t⟩
    good := by
      refine ⟨_,_,k.rapid m,?_⟩
      intro t
      exact (b t).congr (Eventually.of_forall (fun i z => by abel))
    based := by
      apply Subtype.ext
      exact (b _).unique ((Describes.one _ _).congr (Eventually.of_forall (fun j z => (l j z).symm))) }
  exact ⟨M,b⟩

end Reindex
end HaefligerThurston.Receipt
