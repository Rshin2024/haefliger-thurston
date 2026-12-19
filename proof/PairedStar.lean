import PairedContacts

/-! Coning to the selected vertex preserves the prescribed variation,
with one application of the local path estimate. -/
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


lemma walk_any (f : WalkFine R) {d : Bool}
    (m : n ≤ 2*R.price.w k + 2) (u : R.near k true a a)
    (s : Walk (R.near k d) a b n) : R.near (k+1) d a b := by
  cases d
  · exact R.path m u s
  · exact f m u s

lemma star (f : WalkFine R) (u : R.batch S h τ k false n x)
    (q : t ∈ (pack x).support) (b : G) (m : b ∈ t.2.val) :
    R.near (k+1) (τ t.1) b (Bridge.anchor (vert G h) x t) := by
  have d := support_width u pure_slot
  obtain ⟨_,j,j',w⟩ := nearby (vert G h) t q
  obtain ⟨_,_,v,h,_⟩ := (term_at pure_slot u q).read
  have e := v.close _ (h b m) _ (h _ (first_entry t))
  exact walk_any f (n:=j+1) (by omega) (R.self e) (.next (.inl e) (horizontal_path u w))

lemma star_slot (f : WalkFine R) (u : R.batch S h τ k false n x)
    (q : t ∈ (pack x).support) :
    Terms (R.slot S h τ (k+1) false (n+1)) 1 (piece h x (atomOf t)) := by
  have a := term_at pure_slot u q
  obtain ⟨e,L,p,s,d⟩ := a.read
  let g := Bridge.anchor (vert G h) x t
  let D := {b | b ∈ t.2.val}
  have w : R.Good (k+1) (τ t.1) false (Insert.insert g D) := by
    refine ⟨?_,by simp⟩
    intro b hb c hc
    rcases Set.mem_insert_iff.mp hb with rfl|y
    · rcases Set.mem_insert_iff.mp hc with rfl|v
      · exact tag (R.self (R.symm (star f u q _ (first_entry t)))) _
      · exact R.symm (star f u q c v)
    · rcases Set.mem_insert_iff.mp hc with rfl|v
      · exact star f u q b y
      · exact up (p.close _ (s _ y) _ (s _ v))
  rw [piece,color_val,atomOf,coneAt_val]
  apply Terms.signed
  apply Terms.single
  have z := List.length_pos_iff.mpr t.2.property.1
  refine ⟨t.1,_,t.2.val.length,S.mono (Nat.le_succ _) e,
    ⟨_,w,g::t.2.val,rfl,fun _ h => Set.mem_insert_iff.mpr (List.mem_cons.mp h),?_⟩,
    by omega,rfl⟩
  generalize t.2.val = vs at z ⊢
  cases vs with
  | nil => simp at z
  | cons y ys => exact cone_simplex _ _ _

lemma piece_bound (f : WalkFine R) (u : R.batch S h τ k false n x) :
    R.batch S h τ (k+1) false (n+1) (piece h x x) := by
  have a := active_map pure_slot u (piece h x)
    (Q:=R.slot S h τ (k+1) false (n+1)) (m:=1) (fun _ q _ => star_slot f u q)
  rw [mul_one] at a
  exact a.enlarge (R.price.mono (Nat.le_succ _))

end HaefligerThurston.Wall.Tuples.Paired
