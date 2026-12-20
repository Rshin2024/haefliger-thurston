import PairedHorizontalCost

/-! Which normalized lists can occur below a given old label? -/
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

open Bridge.Scale
variable {R : Scale G} {S : Tags I} {V : Tags J} {τ : I → Bool}
    {t s : Pin I G}

variable {P Q : Palette I G} {α : Mark Y} {A : Contraction α} {F : Link I J G}
    {W : Total I J G}


def visible (P : Palette I G) : AddSubgroup (Col I G) :=
  full (fun t => t.1 ∈ P.tag ∧ P.inside (normal t.2.val))

lemma visible_entry (a : x ∈ visible P) (q : t ∈ (pack x).support) :
    t.1 ∈ P.tag ∧ P.inside (normal t.2.val) := full_mem a q

lemma visible_list (t : i ∈ P.tag) (a : P.inside (normal v)) : atList i v ∈ visible P :=
  full_single (fun _ => ⟨t,a⟩)

lemma visible_face (step : Step X P Q) (a : P.inside v) (t : i ∈ P.tag) :
    single i (d G (simplex v)) ∈ visible Q := by
  change singleAddHom i (d G (simplex v)) ∈ visible Q
  rw [simplex,d_q,boundary_word,←AddMonoidHom.comp_apply]
  apply map_words _ (faces_words v)
  intro u h
  exact visible_list (step.old t) (step.face_list (v:=u) (fun _ e => a _ (h.mem e))).1

lemma visible_pair (step : Step X P Q) (p : i ∈ P.tag) (a : P.inside v)
    (z : last v = 1) (b : t ∈ (pack (X.row i)).support) :
    Wall.act (simplex v) (atomOf t) ∈ visible Q := by
  have q : (singleAddHom t.1).comp (pairMap id) (shuffle t.2.val v) ∈ visible Q := by
    apply map_words _ (shuffle_words t.2.val v)
    intro u w
    rw [AddMonoidHom.comp_apply,pairMap_word]
    obtain ⟨x,g⟩ := step.row _ p _ b
    exact visible_list x (path_align w a z t.2.property.1 g).1
  rw [AddMonoidHom.comp_apply,pairMap_val,List.map_id] at q
  rw [atomOf,act_single]
  exact q

lemma visible_boundary (step : Step X P Q) (p : i ∈ P.tag) (a : P.inside v)
    (z : last v = 1) : X.d (atList i v) ∈ visible Q := by
  rw [atList,Matrix.d,total_single,sign_column]
  exact AddSubgroup.add_mem _ (sign_mem _ (visible_face step a p))
    (pin_mem (fun _ => visible_pair step p a z))

end HaefligerThurston.Wall.Tuples.Paired
