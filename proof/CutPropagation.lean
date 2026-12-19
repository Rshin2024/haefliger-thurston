import CutRange

/-! A walk of length k uses at most kc further levels when every
matrix edge changes the level by at most c. -/
noncomputable section
namespace HaefligerThurston.Cut
open Wall Paths Refinement Refinement.Tuples Finsupp Telescope
variable {I B A M N : Type} [Ring A] [AddCommGroup M] [AddCommGroup N]
    {D : DGA A} {L : Shape D} {h : I → ℕ} {n m k r : ℕ}
    {X : Matrix L h} {W : Left L M} {l : List B} {i : I}

variable {lev : I → ℕ} {c : ℕ}

variable [Fintype B]
namespace Division
variable (P : Division W B) {v : Col B I M}

lemma same_level (a : v ∈ far M (Cut.level lev) n) : P.totalH h v ∈ far M (Cut.level lev) n := by
  apply over_image a
  rintro ⟨l,i⟩ t z
  rw [totalH_one]
  apply AddSubgroup.add_mem
  · exact over_one _ t
  · apply sum_mem
    intro b _
    apply over_one
    exact t

variable (w : Nearby X lev c)
include w

lemma residue_far (a : v ∈ far M (Cut.level lev) (n+c)) :
    (P.retreat X).q v ∈ far M (Cut.level lev) n := by
  change v - run W X B (P.totalH h v) - P.totalH h (run W X B v) ∈ _
  have u := row_nearby B w
  exact AddSubgroup.sub_mem _ (AddSubgroup.sub_mem _ (far_mono (Nat.le_add_right _ _) a)
    (far_step _ _ u (P.same_level a))) (P.same_level (far_step _ _ u a))

lemma walk_far (k : ℕ) (a : v ∈ far M (Cut.level lev) (n+k*c)) :
    (P.retreat X).step k v ∈ far M (Cut.level lev) n ∧
    (P.retreat X).walk k v ∈ far M (Cut.level lev) n := by
  induction k generalizing n with
  | zero =>
    rw [Nat.zero_mul,add_zero] at a
    exact ⟨a,AddSubgroup.zero_mem _⟩
  | succ k ih =>
    rw [Nat.succ_mul,←add_assoc,add_right_comm n] at a
    obtain ⟨e,g⟩ := ih a
    rw [Retreat.step_succ,Retreat.walk_succ]
    exact ⟨P.residue_far w e,far_mono (Nat.le_add_right _ _)
      (AddSubgroup.add_mem _ g (P.same_level e))⟩

def radius (n c : ℕ) := (2*(n+1)+1)*c

lemma solve_far {x : I →₀ M} (e : x ∈ far M lev (m+radius n c)) :
    remove (P.solve X (n+1) (line [] x)) ∈ far M (time lev) m := by
  have t : line ([] : List B) x ∈ far M (Cut.level lev) (m+radius n c) := by
    apply over_image e
    intro i u z
    rw [line_one]
    apply over_one
    exact u
  have y := (P.walk_far w (n:=m) (2*(n+1)+1) t).2
  apply far_iff.mpr
  intro p hp
  rw [remove_at]
  exact far_iff.mp y (embed p) hp

end Division
end HaefligerThurston.Cut
