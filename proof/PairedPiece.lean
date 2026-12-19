import PairedEdge

/-! Internal coning on every coefficient of a matrix, with a fresh
center chosen on each contact component. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Paired
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor Relative
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G} {z : Col (I × J) G}

open Bridge

abbrev vert (G : Type) [Group G] (h : I → ℕ) := primary (ringData G) h

def coneAt (h : I → ℕ) (a : G) : Col I G →+ Col I G :=
  diag (fun i => (sign _ (h i)).comp (cone a))

lemma coneAt_val (h : I → ℕ) (a : G) (i : I) (v : Normal G) :
    coneAt h a (single i v) = sign _ (h i) (single i (cone a v)) := by
  rw [coneAt,diag_single,AddMonoidHom.comp_apply,sign_column]

lemma vert_val (h : I → ℕ) (i : I) (v : Normal G) :
    vert G h (single i v) = sign _ (h i) (single i (d G v)) := by
  rw [vert,primary,diag_single,AddMonoidHom.comp_apply,sign_column]
  rfl

lemma coneAt_eq (h : I → ℕ) (a : G) (i : I) (v : Normal G) (e : eps G v = 0) :
    vert G h (coneAt h a (single i v)) + coneAt h a (vert G h (single i v)) = single i v := by
  have t := Tuples.contraction a v
  rw [e,map_zero,sub_zero] at t
  rw [coneAt_val,sign_natural,vert_val,sign_twice,vert_val,sign_natural,coneAt_val,sign_twice,
    ←Finsupp.single_add,t]

lemma coneAt_grade (a : G) (e : x ∈ graded (shape G) h n) :
    coneAt h a x ∈ graded (shape G) h (n+1) := by
  apply column_mem
  intro i hi
  obtain ⟨p,v⟩ := degree_entry e i hi
  rw [coneAt_val]
  exact sign_mem _ (single_degree _ _ (by omega) (cone_supported (Set.mem_univ _) v))

lemma coneAt_low {q : I → ℕ} (h : I → ℕ) (a : G) (e : x ∈ low (Normal G) q n) :
    coneAt h a x ∈ low (Normal G) q n := diag_low _ e

def piece (h : I → ℕ) (x : Col I G) := color (anchor (vert G h) x) (coneAt h)

lemma piece_gr (u : Col I G) (e : x ∈ graded (shape G) h n) :
    piece h u x ∈ graded (shape G) h (n+1) :=
  color_map _ _ (fun _ t a => coneAt_grade a (pin_grade e t))

lemma piece_low {q : I → ℕ} (h : I → ℕ) (u : Col I G) (e : x ∈ low (Normal G) q n) :
    piece h u x ∈ low (Normal G) q n :=
  color_map _ _ (fun _ t a => coneAt_low h a (pin_low e t))

end HaefligerThurston.Wall.Tuples.Paired
