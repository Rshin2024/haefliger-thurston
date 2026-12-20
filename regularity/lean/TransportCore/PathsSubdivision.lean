import TransportCore.PathsComposition
import TransportCore.AssemblyWidth

/-!
# Subdivision with actual tensor coefficients

The simplicial data is only a lift of the object tuples. We prove
the coefficient chain identity directly, requiring no compatibility
of the choices with old degeneracy maps.
-/

noncomputable section
namespace FiniteOrderTools.Paths
open Wall Refinement Finsupp Refinement.Tuples Assembly.Prism

variable {I J K M A : Type} [AddCommGroup M] [Ring A]
  {D : DGA A} {L : Shape D} {h : I → ℕ} {π : J → I} {xs ts : List I}
  {ys : List J} {p : Key I K} {i : I} {keep : I → Prop}

/-- The same test is required for every old face, including the input itself. -/
def Covers (h : I → ℕ) (π : J → I) (P : Plan I J) (xs : List I) :=
  ∀ ts, ts.Sublist xs → ∀ ys, P.Occurs ts ys → Align h π ts ys

lemma Covers.sublist {P : Plan I J} (c : Covers h π P xs) (t : ts.Sublist xs) :
    Covers h π P ts := fun _ e => c _ (e.trans t)

namespace Alphabet
variable (E : Alphabet L K) (W : Left L M) (π : J → I) (keep : I → Prop) (P : Plan I J)

def subdivide : Chain I K M →+ Chain J K M :=
  liftAddHom fun p => (E.pull W π (keep ∘ π) (P.lift (word (vertices p)))).comp (singleAddHom p)

lemma subdivide_single (p : Key I K) (z : M) :
    E.subdivide W π keep P (single p z) =
      E.pull W π (keep ∘ π) (P.lift (word (vertices p))) (single p z) := by
  rw [subdivide,liftAddHom_apply_single];rfl

lemma subdivide_line {u : Chain I K M} (hu : u ∈ line K M xs) :
    E.subdivide W π keep P u = E.pull W π (keep ∘ π) (P.lift (word xs)) u := by
  apply each_eq
  intro p hp
  rw [E.subdivide_single,hu _ hp]

lemma subdivide_root {i : I} (hi : keep i) (e : π (P.center i []) = i) (z : M) :
    E.subdivide W π keep P (root K i z) = root K (P.center i []) z := by
  rw [E.subdivide_line W π keep P (root_line _ _ _),P.vertex,E.pull_word]
  let j := P.center i []
  have a := E.pick_hit W π (keep ∘ π) (p:=(i,[])) (y:=j) e [] z
  change E.pick W π _ [j] (root K i z) = E.via π _ j [] 1 (root K i z) at a
  rw [a,E.via_nil_root,map_one D.e,one_smul,gate,ite_eq_left (show (keep ∘ π) j from by change keep (π (P.center i []));rw [e];exact hi)]

variable {π keep P}

lemma subdivide_tensor (s : Strict h (vertices p)) (c : Covers h π P (vertices p)) (z : M) :
    E.lengthSign J M (E.tensor W J (E.subdivide W π keep P (single p z))) =
      E.subdivide W π keep P (E.lengthSign I M (E.tensor W I (single p z))) := by
  rw [E.subdivide_single,E.lengthSign_line (E.tensor_single W p z),sign_natural,
    E.subdivide_line W π keep P (E.tensor_single W p z)]
  let left := (E.lengthSign J M).comp ((E.tensor W J).comp
    ((E.pull W π (keep ∘ π)).flip (single p z)))
  let right := (sign (Chain J K M) ((vertices p).length-1)).comp
    ((E.pull W π (keep ∘ π)).flip (E.tensor W I (single p z)))
  refine eq_words (P.support (vertices p)) left right ?_
  intro ys t
  change E.lengthSign J M (E.tensor W J (E.pull W π _ (word ys) (single p z))) =
    sign _ _ (E.pull W π _ (word ys) (E.tensor W I (single p z)))
  rw [E.pull_word,E.lengthSign_line (E.tensor_line W
    (E.pick_line W _ s (c _ (List.Sublist.refl _) ys t) z)),t.length,E.pick_tensor]

lemma subdivide_selected (s : Strict h (vertices p)) (r : Safe keep (vertices p))
    (c : Covers h π P (vertices p)) (d : keep (last p)) (t : ts.Sublist (vertices p)) (z : M) :
    E.subdivide W π keep P (E.pick W id keep ts (single p z)) =
      E.pull W π (keep ∘ π) (P.lift (word ts)) (single p z) := by
  rw [E.subdivide_line W π keep P (E.pick_line W keep s (.ident s t) z)]
  refine eq_words (P.support ts)
    ((E.pull W π (keep ∘ π)).flip (E.pick W id keep ts (single p z)))
    ((E.pull W π (keep ∘ π)).flip (single p z)) ?_
  intro ys v
  change E.pull W π _ (word ys) _ = E.pull W π _ (word ys) _
  rw [E.pull_word,E.pick_composition W s r t d (c _ t _ v)]

lemma subdivide_old_faces (s : Strict h (vertices p)) (r : Safe keep (vertices p))
    (c : Covers h π P (vertices p)) (d : keep (last p)) (z : M) :
    E.subdivide W π keep P (E.horiz W keep (single p z)) =
      E.pull W π (keep ∘ π) (P.lift (faces (vertices p))) (single p z) := by
  have a := E.pick_horiz W id keep s (.ident s (List.Sublist.refl _)) r z
  rw [E.pick_identity W s d] at a
  rw [a]
  refine eq_words (faces_words (vertices p))
    ((E.subdivide W π keep P).comp ((E.pull W id keep).flip (single p z)))
    (((E.pull W π (keep ∘ π)).flip (single p z)).comp P.lift) ?_
  intro us e
  change E.subdivide W π keep P (E.pull W id keep (word us) (single p z)) =
      E.pull W π _ (P.lift (word us)) (single p z)
  rw [E.pull_word,E.subdivide_selected W s r c d (sublist e)]

lemma subdivide_horiz (s : Strict h (vertices p)) (r : Safe keep (vertices p))
    (c : Covers h π P (vertices p)) (d : keep (last p)) (z : M) :
    E.horiz W (keep ∘ π) (E.subdivide W π keep P (single p z)) =
      E.subdivide W π keep P (E.horiz W keep (single p z)) := by
  rw [E.subdivide_old_faces W s r c d,E.subdivide_single,← boundary_word,← P.chain]
  refine eq_words (P.support (vertices p))
    ((E.horiz W (keep ∘ π)).comp ((E.pull W π (keep ∘ π)).flip (single p z)))
    (((E.pull W π (keep ∘ π)).flip (single p z)).comp (Tuples.boundary J)) ?_
  intro ys e
  change E.horiz W _ (E.pull W π _ (word ys) (single p z)) =
    E.pull W π _ (Tuples.boundary J (word ys)) (single p z)
  have m := c _ (List.Sublist.refl _) _ e
  rw [E.pull_word,boundary_word,E.pick_horiz W _ _ s m (m.safe s r)]

theorem subdivide_boundary (s : Strict h (vertices p)) (r : Safe keep (vertices p))
    (c : Covers h π P (vertices p)) (d : keep (last p)) (z : M) :
    E.boundary W (keep ∘ π) (E.subdivide W π keep P (single p z)) =
      E.subdivide W π keep P (E.boundary W keep (single p z)) := by
  rw [E.boundary_eq,E.boundary_eq,map_add,E.subdivide_horiz W s r c d,E.subdivide_tensor W s c]

end Alphabet
end FiniteOrderTools.Paths
