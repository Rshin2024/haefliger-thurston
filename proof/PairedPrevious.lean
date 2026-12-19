import PairedTranslate

/-! Restore the right normalization factors of the old boundary. -/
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

variable {T : Set I} {B : Finset (G × G)} {U : Net G}
   (pr : R.Rows S h (fun _ => false) X.row p 0) (room : R.Room p)
   (step : Step X P Q) (permit : Permitted P R S)
   (agree : Matched h l F n Q) (ready : Ready X A F n)
   (bound : Bound R S V h l F Q n k)


include ready bound in
lemma visible_terms (v' : R.Before S h r (n-1) x) (e : 0 < n)
    (a : x ∈ visible Q) :
    R.Big S V h l (k+r+2) n (F x) := by
  let L := k+r
  let P' := R.slot (Scale.joint S (united V)) (ht h (Bridge.rank l))
      (mixed fresh) (L+1) false n
  have f : Terms P' (R.price.w r * R.price.w (L+1)) (F x) := by
    apply active_map pure_slot v'
    intro t w g
    obtain ⟨i,j⟩ := visible_entry a w
    obtain ⟨_,_,_,_,q⟩ := g.read
    have c : h t.1+(normal t.2.val).length=n := by rw [normal_length];omega
    have b := bound.cost t.1 i _ j (normal_last _) c
    have u := move_batch (b.inc (show k ≤ L from Nat.le_add_right _ _))
      (R.mono (show r ≤ L from Nat.le_add_left _ _) (restore_last g))
    change Terms _ _ (F (atList t.1 t.2.val))
    rw [ready.right.restore]
    exact u
  exact (f.relax (fun _ u => slot.inc u (Nat.le_succ _))).enlarge
    ((Nat.mul_le_mul_right _ (R.price.mono (show r ≤ L+1 by unfold L;omega))).trans
      (R.price.times _))

include ready bound permit step pr room

lemma previous (ti : i ∈ P.tag) (a : P.inside v) (e : last v = 1)
    (d : h i+v.length=n+1) (c : n ≤ p) :
    R.Big S V h l (k+6) n (F (X.d (atList i v))) := by
  by_cases q : n=0
  · subst n
    rw [Matrix.d,total_bottom X.small (list_degree _ d),map_zero]
    exact Terms.empty
  have g := pr.many_d X.small (permit.old_list ti a d) room c
  exact visible_terms ready bound g (Nat.pos_of_ne_zero q) (visible_boundary step ti a e)

lemma aim_bound (ti : i ∈ P.tag) (a : P.inside v) (e : last v = 1)
    (d : h i+v.length=n+1) (c : n ≤ p) :
    R.Big S V h l (k+7) n (aim X J F (atList i v)) := by
  rw [aim_val]
  exact ((into_old V l (permit.old_list ti a d)).inc (by omega)).sub
    (previous pr room step permit ready bound ti a e d c)

end HaefligerThurston.Wall.Tuples.Paired
