import EvaluationPostRadius
/-!
# The two pointwise rules on the original stage ball

Each unary call uses just one operand. Equality of unsmoothed evaluations
on equal operands is exact, so the same is true after smoothing.
-/
noncomputable section
namespace HaefligerThurston.Post
open Rapid Evaluation Width Smooth Slots
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {s t : ℝ} {N : ℕ}

def unaryRaw (hs : s ≤ 1) (N : ℕ) (g : Input ι) (u w : Param)
    (i : Single ι s N) : GroupOf ι :=
  Tagged.single hs N (firstArg ι) i ⟨fun _ => g,u,w⟩

omit [Nonempty ι] in
lemma unaryRaw_eq (hs : s ≤ 1) (i : Single ι s N) (p : Batch ι) (b : Bool) :
    Tagged.single hs N (pairField ι b) i p = unaryRaw hs N (p.g b) p.u p.w i := by
  have e := unary_input hs (FreeGroup.of i) p.g p.u p.w b
  rw [standalone,Alphabet.word,Alphabet.word,FreeGroup.lift_apply_of,FreeGroup.lift_apply_of] at e
  exact Subtype.ext e

omit [Nonempty ι] in
lemma unaryRaw_product (hs : s ≤ 1) (i : Single ι s N) (p : Batch ι) :
    Tagged.single hs N (productArg ι) i p =
      unaryRaw hs N ((p.g false).comp (p.g true)) p.u p.w i := by
  have e := unary_product hs (FreeGroup.of i) p.g p.u p.w
  rw [standalone,Alphabet.word,Alphabet.word,FreeGroup.lift_apply_of,FreeGroup.lift_apply_of] at e
  exact Subtype.ext e

namespace Radius
variable (a : Radius) (u w : Param)
    (P : Device (Space ι)) (x y : GroupOf ι)

def oneRule (hs : s ≤ 1) (N : ℕ) (x : GroupOf ι) (i : Single ι s N) : GroupOf ι :=
  zoom a.val a.pos (P.smoothDiff N u (unaryRaw hs N (a.project x) u w i))

def twoRule (he : t ≤ 1) (N : ℕ) (x y : GroupOf ι) (j : Pair ι t N) : GroupOf ι :=
  zoom a.val a.pos (P.smoothDiff N u (Tagged.binary he N ι j (a.inward u w x y)))

lemma first (hs : s ≤ 1) (N : ℕ) :
    a.out (a.inward u w x y) ∘ (Post.smooth P N ∘ Tagged.single hs N (firstArg ι)) =
      a.oneRule u w P hs N x := by
  funext i
  exact congrArg (fun z => zoom a.val a.pos (P.smoothDiff N u z))
    (unaryRaw_eq hs i (a.inward u w x y) false)

lemma second (hs : s ≤ 1) (N : ℕ) :
    a.out (a.inward u w x y) ∘ (Post.smooth P N ∘ Tagged.single hs N (nextArg ι)) =
      a.oneRule u w P hs N y := by
  funext i
  exact congrArg (fun z => zoom a.val a.pos (P.smoothDiff N u z))
    (unaryRaw_eq hs i (a.inward u w x y) true)

lemma product (hs : s ≤ 1) (N : ℕ) (hx : Inside x.val a.val) (hy : Inside y.val a.val) :
    a.out (a.inward u w x y) ∘ (Post.smooth P N ∘ Tagged.single hs N (productArg ι)) =
      a.oneRule u w P hs N (x*y) := by
  funext i
  rw [oneRule,a.project_mul hx hy]
  exact congrArg (fun z => zoom a.val a.pos (P.smoothDiff N u z))
    (unaryRaw_product hs i (a.inward u w x y))

lemma binary (he : t ≤ 1) (N : ℕ) :
    a.out (a.inward u w x y) ∘ (Post.smooth P N ∘ Tagged.binary he N ι) =
      a.twoRule u w P he N x y := rfl

end Radius
end HaefligerThurston.Post
