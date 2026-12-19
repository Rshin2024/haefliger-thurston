import BridgeAcyclic

/-! A center for an old column is always taken from that very
column, and from the input to the current vertical sweep. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor Relative
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G} {z : Col (I × J) G}

variable {t u : Pin (I × J) G}

lemma col_scope (i : I) (y : Col J G) :
    col i y ∈ full (fun t => t.1.1 = i) := by
  apply column_mem
  intro j _
  rw [col_single]
  generalize y j = a
  induction a using normal_induction with
  | zero => simp
  | neg _ ih => rw [single_neg];exact AddSubgroup.neg_mem _ ih
  | add _ _ ih ik => rw [single_add];exact AddSubgroup.add_mem _ ih ik
  | init v vs => exact full_single (fun _ => rfl)

lemma scope (a : link (d0 h Y) z t u) : t.1.1 = u.1.1 := by
  obtain ⟨⟨i,j⟩,v⟩ := t
  have f := a.2
  change u ∈ (pack (d0 h Y (single (i,j) (simplex v.val)))).support at f
  rw [←col_single,d0_col] at f
  exact (full_mem (sign_mem (h i) (col_scope i _)) f).symm

lemma walk_scope (a : Walk (link (d0 h Y) z) t u n) : t.1.1 = u.1.1 := by
  induction a with
  | nil => rfl
  | next e _ ih => exact (e.elim scope (fun e => (scope e).symm)).trans ih

theorem original (h : I → ℕ) (Y : Matrix (shape G) l) (e : t ∈ (pack z).support) :
    let s := site (d0 h Y) z t
    s ∈ (pack z).support ∧ s.1.1 = t.1.1 ∧ anchor (d0 h Y) z t ∈ s.2.val := by
  obtain ⟨p,_,_,w⟩ := nearby (d0 h Y) _ e
  exact ⟨p,(walk_scope w).symm,first_entry _⟩

end HaefligerThurston.Wall.Tuples.Bridge
