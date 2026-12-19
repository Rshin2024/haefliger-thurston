import PlusGermSign

/-!
# Positive subnerves and changes of coordinates at vertices

The construction is shared by the germ and linear nerves. The arrow
from i to j is required to have positive determinant, for every pair.
-/
noncomputable section
namespace HaefligerThurston.Geometric.Plus
open scoped Topology
open Filter
variable {n k : ℕ}

structure System (n : ℕ) where
  D : Diagram
  linear : Diagram.Transform D (bar (G n))
  act : ∀ k, (IX k → G n) → D.obj k → D.obj k
  act_cont : ∀ k U, Continuous (act k U)
  act_one : ∀ k a, act k (fun _ => 1) a = a
  act_face : ∀ k i U a, D.face k i (act (k+1) U a) =
    act k (U ∘ i.succAbove) (D.face k i a)
  act_linear : ∀ k U a i j, (linear.app k (act k U a)).val i j =
    U j * (linear.app k a).val i j * (U i)⁻¹

namespace System
variable (S : System n)

def PositiveAt (a : S.D.obj k) : Prop := ∀ i j, Positive ((S.linear.app k a).val i j)

lemma positive_clopen_level (k : ℕ) :
    IsClopen {a : S.D.obj k | S.PositiveAt a} := by
  unfold PositiveAt
  simp only [Set.ofPred_forall]
  refine isClopen_iInter_of_finite (fun i => isClopen_iInter_of_finite (fun j => ?_))
  exact (positive_clopen n).preimage ((continuous_apply j).comp
    ((continuous_apply i).comp (S.linear.app k).continuous.subtype_val))

lemma linear_face (i : IX (k+1)) (a : S.D.obj (k+1)) (j l : IX k) :
    (S.linear.app k (S.D.face k i a)).val j l =
      (S.linear.app (k+1) a).val (i.succAbove j) (i.succAbove l) := by
  rw [S.linear.respects]
  rfl

lemma positive_face (i : IX (k+1)) (a : S.D.obj (k+1)) (h : S.PositiveAt a) :
    S.PositiveAt (S.D.face k i a) := by
  intro j l
  rw [linear_face]
  exact h _ _

def oriented : Diagram where
  obj k := {a : S.D.obj k // S.PositiveAt a}
  face k i := ⟨fun a => ⟨S.D.face k i a.val,S.positive_face i _ a.property⟩,
    by
      apply Continuous.subtype_mk
      exact (S.D.face k i).continuous.comp continuous_subtype_val⟩

def forget : Diagram.Transform S.oriented S.D where
  app _ := ⟨Subtype.val,continuous_subtype_val⟩
  respects _ _ _ := rfl

def adjust (a : S.D.obj k) (j : IX k) (M : G n) (i : IX k) : G n :=
  change ((S.linear.app k a).val j i * M)

lemma adjusted_positive (a : S.D.obj k) (j : IX k) (M : G n) :
    S.PositiveAt (S.act k (S.adjust a j M) a) := by
  intro i l
  rw [S.act_linear]
  let A := S.linear.app k a
  let U := S.adjust a j M
  have good (r : IX k) : Positive (U r * (A.val j r * M)) := change_mul_pos _
  have eq : U l * A.val i l * (U i)⁻¹ =
      (U l * (A.val j l * M)) * (U i * (A.val j i * M))⁻¹ := by
    rw [A.property.product j i l,mul_inv_rev,mul_inv_rev]
    simp only [mul_assoc,mul_inv_cancel_left]
  exact eq.symm ▸ ((good l).mul ((positive_inv _).mpr (good i)))

def orient (a : S.D.obj k) (j : IX k) (M : G n) : S.oriented.obj k :=
  ⟨S.act k (S.adjust a j M) a,S.adjusted_positive a j M⟩

lemma orient_face (p : IX (k+1)) (a : S.D.obj (k+1)) (i : IX k) (M : G n) :
    S.oriented.face k p (S.orient a (p.succAbove i) M) =
      S.orient (S.D.face k p a) i M := by
  apply Subtype.ext
  change S.D.face k p (S.act _ _ _) = S.act _ _ _
  rw [S.act_face]
  have eq : S.adjust a (p.succAbove i) M ∘ p.succAbove =
      S.adjust (S.D.face k p a) i M := by
    funext j
    simp only [Function.comp_apply,adjust,S.linear_face]
  rw [eq]

lemma orient_change (a : S.D.obj k) (i j : IX k) (M : G n) :
    S.orient a j ((S.linear.app _ a).val i j * M) = S.orient a i M := by
  have eq : S.adjust a j ((S.linear.app _ a).val i j * M) = S.adjust a i M := by
    funext l
    rw [adjust,adjust,← mul_assoc,← (S.linear.app _ a).property.product]
  exact Subtype.ext (congrArg (fun U => S.act k U a) eq)

lemma orient_sign (a : S.D.obj k) (i : IX k) (M : G n) :
    S.orient a i (change M) = S.orient a i M := by
  have eq : S.adjust a i (change M) = S.adjust a i M :=
    funext fun _ => change_after _ _
  exact Subtype.ext (congrArg (fun U => S.act k U a) eq)

lemma orient_fixed (a : S.oriented.obj k) (i : IX k) {M : G n} (h : Positive M) :
    S.orient a.val i M = a := by
  have eq : S.adjust a.val i M = fun _ => 1 :=
    funext fun j => change_pos ((a.property i j).mul h)
  apply Subtype.ext
  change S.act _ _ _ = _
  rw [eq,S.act_one]

lemma orient_cont (k : ℕ) (i : IX k) :
    Continuous (fun p : S.D.obj k × G n => S.orient p.1 i p.2) := by
  apply Continuous.subtype_mk
  apply continuous_iff_continuousAt.mpr
  intro p
  have ev : ∀ᶠ q : S.D.obj k × G n in 𝓝 p,
      S.adjust q.1 i q.2 = S.adjust p.1 i p.2 := by
    have eq (j : IX k) : ∀ᶠ q : S.D.obj k × G n in 𝓝 p,
        S.adjust q.1 i q.2 j = S.adjust p.1 i p.2 j := by
      have c : Continuous (fun q : S.D.obj k × G n => (S.linear.app k q.1).val i j * q.2) :=
        (((continuous_apply j).comp ((continuous_apply i).comp
          ((S.linear.app k).continuous.comp continuous_fst).subtype_val))).mul continuous_snd
      exact (c.tendsto p).eventually (change_local _)
    filter_upwards [eventually_all.mpr eq] with q hq
    exact funext hq
  apply ((S.act_cont k (S.adjust p.1 i p.2)).comp continuous_fst).continuousAt.congr_of_eventuallyEq
  filter_upwards [ev] with q e
  exact congrArg (fun U => S.act k U q.1) e

end System
end HaefligerThurston.Geometric.Plus
