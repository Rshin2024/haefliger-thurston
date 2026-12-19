import PairedCycle

/-! Horizontal coning joins only simplices at the same label.
Every step stays in the original scale of that label. -/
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


def WalkFine (R : Scale G) :=
  ∀ {k n : ℕ} {a b : G}, n ≤ 2*R.price.w k + 2 → R.near k true a a →
    Walk (R.near k true) a b n → R.near (k+1) true a b

lemma packed_face (u : Bridge.link (vert G h) x t s) :
    s.1=t.1 ∧ ∀ g ∈ s.2.val, g ∈ t.2.val := by
  let U := full (fun s : Pin I G => s.1=t.1 ∧ ∀ g ∈ s.2.val, g ∈ t.2.val)
  have e : vert G h (atomOf t) ∈ U := by
    rw [atomOf,vert_val]
    apply sign_mem
    change (singleAddHom t.1) (d G (simplex t.2.val)) ∈ U
    rw [simplex,d_q,boundary_word,←AddMonoidHom.comp_apply]
    apply map_words _ (faces_words t.2.val)
    intro l f
    exact full_single (fun _ => ⟨rfl,fun _ e => f.mem e⟩)
  exact full_mem e u.2

lemma horizontal_close (a : R.batch S h τ k false n x) (g : Bridge.link (vert G h) x t s) :
    R.near k (τ t.1) (first t) (first s) := by
  have u := term_at pure_slot a g.1
  obtain ⟨_,_,q,p,_⟩ := u.read
  exact q.close _ (p _ (first_entry t)) _ (p _ ((packed_face g).2 _ (first_entry s)))

lemma horizontal_path (a : R.batch S h τ k false n x)
    (e : Walk (Bridge.link (vert G h) x) t s m) :
    Walk (R.near k (τ t.1)) (first t) (first s) m := by
  induction e with
  | nil => exact .nil _
  | @next u v z m g _ ih =>
    rcases g with g|g
    · rw [(packed_face g).1] at ih
      exact .next (.inl (horizontal_close a g)) ih
    · rw [(packed_face g).1]
      exact .next (.inr (horizontal_close a g)) ih

end HaefligerThurston.Wall.Tuples.Paired
