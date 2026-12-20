import TelescopeMatrix
import CutVisible

/-! All time-cone edges lie in adjacent levels. The comparison of
the marked generators cancels the two visible augmentations. -/
noncomputable section
namespace HaefligerThurston.Telescope.Ladder
open Wall Paths Refinement Refinement.Tuples Finsupp Cut
variable {I B A M N : Type} [Ring A] [AddCommGroup M] [AddCommGroup N]
    {D : DGA A} {L : Shape D} {h : I → ℕ} {n m k r : ℕ}
    {X : Matrix L h} {W : Left L M} {l : List B} {i : I}

variable (S : Ladder L)


lemma include_near {n m : ℕ} (a : Near 1 m n) (x : S.basis n →₀ A) :
    S.includeAt n x ∈ over A (fun j => Near 1 m (S.time j)) := by
  apply each_mem
  intro i _
  rw [includeAt,place_one]
  apply over_one
  exact a

lemma nearby : Nearby S.totalMatrix S.time 1 := by
  intro i
  refine (over_iff (x:=S.totalMatrix.row i) (P:=fun j => Near 1 (S.time i) (S.time j))).mp ?_
  cases i with
  | level n i => exact S.include_near (Near.self _ n) _
  | shift n i =>
    change S.row (.shift n i) ∈ over A (fun j => Near 1 n (S.time j))
    rw [row]
    apply AddSubgroup.sub_mem
    · apply AddSubgroup.sub_mem
      · apply over_one
        exact ⟨by dsimp only [time];omega,le_rfl⟩
      · exact S.include_near (Near.self ..) _
    · apply each_mem
      intro j _
      rw [suspend,place_one]
      apply over_one
      exact Near.self .. 

structure Based (S : Ladder L) where
  mark : ∀ k, Mark (S.matrix k)
  arrow : ∀ k, (S.arrow k).row (mark (k+1)).at0 = (mark k).base

variable {S} (a : Based S)
include a

theorem visible : Visible S.totalMatrix (fun _ => True) := by
  refine ⟨fun _ _ => trivial,fun _ _ => trivial,?_⟩
  intro p _ hp
  rw [←aug_value]
  change aug D _ (S.row p) = _
  cases p with
  | level n i =>
    rw [row,includeAt,aug_place]
    exact marked (a.mark _) _ hp
  | shift n i =>
    have t := Nat.succ.inj (show S.height (n+1) i+1=1 from hp)
    have b := ((a.mark _).unique _).mp t
    rw [row,map_sub,map_sub,Left.row_zero _ i t,map_zero,map_zero,sub_zero,includeAt,
      aug_place,aug_one,b,a.arrow,Mark.base,aug_one,sub_self]

end HaefligerThurston.Telescope.Ladder
