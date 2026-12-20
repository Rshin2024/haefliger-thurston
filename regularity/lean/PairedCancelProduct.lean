import PairedShuffle

/-! Shuffle terms cancel in the quotient by positive coefficient chains.
The vertices of a surviving old row may be arbitrary group elements. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Paired
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor Relative
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G} {z : Col (I × J) G}

open Bridge

open Coords
open scoped Classical
variable {i : I} {v u : List G} {a b : G}

variable {α : Mark Y} {A : Contraction α} {F : Link I J G} {w : Total I J G}

variable {P Q : Palette I G} (step : Step X P Q)

variable (g : Ready X A F n) (M : Matched h l F n Q)
    (t : i ∈ P.tag) (s : P.inside v) (b' : last v=1) (c : h i + v.length=n+1)


include step g M t s b' c

lemma mixed_pair (q : Pin I G) (hq : q ∈ (pack (X.row i)).support) :
    F (Wall.act (simplex v) (atomOf q)) - F (Wall.act (simplex (v.map P.P.f)) (atomOf q))
      ∈ low (Normal G) (totalHeight h l) n := by
  have f : h i ≠ 0 := by
    intro e
    simp [zero_row X e] at hq
  have w := input_size (X.homogeneous i) hq
  let U := (F.comp (singleAddHom q.1))
  let L := low (Normal G) (totalHeight h l) n
  have b : ∀ z, Tuples.Path q.2.val v z →
      (U.comp (pairMap id) - U.comp (pairMap P.P.f)) (word z) ∈ L := by
    intro z e
    simp only [AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,
      pairMap_word]
    change F (atList q.1 _) - F (atList q.1 _) ∈ _
    rw [g.right.restore _ (z.map (output id)),g.right.restore _ (z.map (output P.P.f)),
      path_end e id rfl b',path_end e P.P.f P.P.one b',←map_sub]
    apply act_low
    obtain ⟨u,r⟩ := step.row _ t _ hq
    have d := path_align e s b' q.2.property.1 r
    exact M _ u _ _ (by
      rw [normal_length,List.length_map];have := e.length;omega) (normal_last _) (normal_last _) d
  have e := map_words b (shuffle_words q.2.val v)
  simp only [AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,
    pairMap_val,List.map_id] at e
  rw [atomOf,act_single,act_single]
  exact e

lemma mixed_all :
    F (Wall.act (simplex v) (X.row i)) - F (Wall.act (simplex (v.map P.P.f)) (X.row i))
      ∈ low (Normal G) (totalHeight h l) n := by
  apply pin_mem (f:=F.comp (Wall.act (simplex v)) - F.comp (Wall.act (simplex (v.map P.P.f))))
  exact mixed_pair step g M t s b' c

end HaefligerThurston.Wall.Tuples.Paired
