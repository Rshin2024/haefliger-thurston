import ThinCompareNatural

/-!
# Equality when a cycle is narrow in two different first directions

Lift the pair of cycles to weight b dominating the given weight a,
contract at scale exp(-b), and work in the all-thin model at a. The
ordinary input arrays are only required to be admissible at their
respective endpoints. The linear changes need not be isometries.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal.Comparison
open Rapid Filter AffinePlot Placement.Linear
open Assembly.Rates (Dominates)

variable {I P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {a b : Weight I} {p : ℕ} {M : I → (ℝ × P) ≃L[ℝ] (ℝ × P)}
  {Y : Type} [AddCommGroup Y] {Z : Assembly.Complex Y}

theorem contraction (e : Dominates b.val a.val) (low : ∀ r : Weight I, Lower r ℝ P (p+1))
    (x : (slots b ℝ P).Q.cycles (p+1)) :
    (forget a ℝ P).map (p+1) ((slots a (ℝ × P) Trivial).Q.cls (p+1) ((into e P).cyc (p+1) x)) =
      (slots a ℝ P).Q.cls (p+1) ((drop e ℝ P).cyc (p+1) x) := by
  let h := (Length.full b).stable P low
  have k := congrArg ((drop e ℝ P).map (p+1))
    (h.project_identity ((slots b ℝ P).Q.cls (p+1) x))
  rw [Assembly.ChainMap.map_cls,Assembly.ChainMap.map_cls,Assembly.ChainMap.map_cls] at k
  rw [Assembly.ChainMap.map_cls]
  apply Eq.trans _ k
  exact congrArg ((slots a ℝ P).Q.cls (p+1)) (Subtype.ext (forget_into e x.val))

theorem all_comparison (h : Oriented a M)
    (low : ∀ r : Weight I, Lower r (ℝ × P) Trivial (p+1))
    (e : Dominates b.val a.val) (x y : (slots b ℝ P).Q.cycles (p+1))
    (he : ∀ i, y.val i = (linearMap (M i)).linear (x.val i)) :
    (slots a (ℝ × P) Trivial).Q.cls (p+1) ((into e P).cyc (p+1) y) =
      (slots a (ℝ × P) Trivial).Q.cls (p+1) ((into e P).cyc (p+1) x) := by
  let k := h.stable low
  have hy : (into e P).cyc (p+1) y = k.projected.cyc (p+1) ((into e P).cyc (p+1) x) :=
    Subtype.ext (funext (into_commutes M e he))
  rw [hy,← Assembly.ChainMap.map_cls,k.project_identity]

theorem directions (h : Oriented a M)
    (strip : ∀ r : Weight I, Lower r ℝ P (p+1))
    (full : ∀ r : Weight I, Lower r (ℝ × P) Trivial (p+1))
    (x y : (slots a ℝ P).Q.cycles (p+1))
    (he : ∀ i, y.val i = (linearMap (M i)).linear (x.val i)) :
    (slots a ℝ P).Q.cls (p+1) y = (slots a ℝ P).Q.cls (p+1) x := by
  obtain ⟨b,e,u,v,rfl,rfl⟩ := better_pair x y
  rw [← contraction e strip v,← contraction e strip u,all_comparison h full e u v he]

theorem placed (h : Oriented a M)
    (strip : ∀ r : Weight I, Lower r ℝ P (p+1))
    (full : ∀ r : Weight I, Lower r (ℝ × P) Trivial (p+1))
    (K : Assembly.Packing (slots a ℝ P) Z (p+1))
    (x y : (slots a ℝ P).Q.cycles (p+1))
    (he : ∀ i, y.val i = (linearMap (M i)).linear (x.val i)) :
    K.value ((slots a ℝ P).Q.cls (p+1) y) = K.value ((slots a ℝ P).Q.cls (p+1) x) :=
  congrArg K.value (directions h strip full x y he)

theorem directions_two (h : Oriented a M) (x y : (slots a ℝ P).Q.cycles 2)
    (he : ∀ i, y.val i = (linearMap (M i)).linear (x.val i)) :
    (slots a ℝ P).Q.cls 2 y = (slots a ℝ P).Q.cls 2 x :=
  directions h (fun _ => below_two _ _ _) (fun _ => below_two _ _ _) x y he

theorem placed_two (h : Oriented a M) (K : Assembly.Packing (slots a ℝ P) Z 2)
    (x y : (slots a ℝ P).Q.cycles 2)
    (he : ∀ i, y.val i = (linearMap (M i)).linear (x.val i)) :
    K.value ((slots a ℝ P).Q.cls 2 y) = K.value ((slots a ℝ P).Q.cls 2 x) :=
  congrArg K.value (directions_two h x y he)

end HaefligerThurston.ThinArray.Internal.Comparison
