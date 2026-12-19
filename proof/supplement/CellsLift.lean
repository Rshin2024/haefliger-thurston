import CellsChoose

/-! A bound on extension of disk lifts gives the corresponding lift of
maps on any relative CW complex with cells in that range. -/
noncomputable section
namespace HaefligerThurston.Cells
open scoped unitInterval Topology
open Metric
open Topology Set RelCWComplex
variable {X E B : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace E] [TopologicalSpace B]
variable {C D : Set X} [RelCWComplex C D] {n d : ℕ}

def Extends (S : Set X) (p : E → B) (f : X → B) (g : X → E) : Prop :=
  ContinuousOn g S ∧ ∀ x ∈ S, p (g x) = f x

variable {p : E → B} {f : X → B} {g : X → E}

lemma one_cell (hp : Fills p d) (hf : ContinuousOn f C) (hd : n ≤ d)
    (hg : Extends (levels C n) p f g) (a : cell C n) :
    ∃ h : C(Cell n,E), (∀ t, h (inc n t) = g (characteristic a (inc n t))) ∧
      ∀ u, p (h u) = f (characteristic a u) := by
  let b : C(Cell n,B) := ⟨fun z => f (characteristic a z),
    hf.comp_continuous (characteristic a).continuous
      fun z => (closedCell_subset_complex n a) ⟨z.val,z.property,rfl⟩⟩
  let q := (characteristic a).comp (inc n)
  let t : C(Skin n,E) := ⟨fun z => g (q z),hg.1.comp_continuous q.continuous
    (boundary_previous a)⟩
  exact hp n hd b t (fun z => hg.2 _ (boundary_previous a z))

lemma one_level (hp : Fills p d) (hf : ContinuousOn f C) (hd : n ≤ d)
    (hg : Extends (levels C n) p f g) :
    ∃ h : X → E, EqOn h g (levels C n) ∧ Extends (levels C (n+1)) p f h := by
  choose v ev qv using one_cell hp hf hd hg
  obtain ⟨h,previous_eq,whole_eq⟩ := change_interior C n g v ev
  have hc : ContinuousOn h (levels C n) := hg.1.congr previous_eq
  refine ⟨h,previous_eq,?_,?_⟩
  · apply level_continuous h (hc.mono (skeletonLT C n).base_subset)
    intro i hi a
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with he|rfl
    · exact hc.mono (previous he a)
    exact via_disk a _ _ (whole_eq a)
  intro x hx
  rw [←next_level] at hx
  rcases hx with y|y
  · rw [previous_eq y]
    exact hg.2 x y
  obtain ⟨a,z,hz,rfl⟩ := mem_iUnion.mp y
  have he := whole_eq a ⟨z,hz⟩
  exact (congrArg p he).trans (qv _ _)

lemma all_levels (hp : Fills p d) (hf : ContinuousOn f C)
    (hd : n ≤ d+1) (hg : Extends D p f g) :
    ∃ h : X → E, EqOn h g D ∧ Extends (levels C n) p f h := by
  induction n with
  | zero =>
    exact ⟨g,fun _ _ => rfl,by simpa [levels,skeletonLT_zero_eq_base] using hg⟩
  | succ n ih =>
    obtain ⟨a,e,s⟩ := ih (by omega)
    obtain ⟨h,j,t⟩ := one_level hp hf (n:=n) (by omega) s
    exact ⟨h,(j.mono (skeletonLT C n).base_subset).trans e,t⟩

def Bound (C : Set X) {D} [RelCWComplex C D] (d : ℕ) : Prop :=
  ∀ j : ℕ, d < j → IsEmpty (cell C j)

lemma level_full (h : Bound C d) : levels C (d+1) = C := by
  refine subset_antisymm (skeletonLT C _).subset_complex ?_
  conv_lhs => rw [←RelCWComplex.union (C:=C)]
  refine union_subset (skeletonLT C _).base_subset ?_
  apply iUnion_subset
  intro j
  apply iUnion_subset
  intro i
  have le : j ≤ d := by
    by_contra! he
    exact (h j he).false i
  exact previous (Nat.lt_succ_of_le le) i

theorem lift (hd : Bound C d) (hp : Fills p d) (hf : ContinuousOn f C)
    (hg : Extends D p f g) :
    ∃ h : X → E, EqOn h g D ∧ Extends C p f h := by
  have h := all_levels hp hf (le_refl _) hg
  rwa [level_full hd] at h

end HaefligerThurston.Cells
