import CutError
import PathsPropagation

/-! Range of propagation as an exact additive subgroup bound. -/
noncomputable section
namespace HaefligerThurston.Cut
open Wall Paths Refinement Refinement.Tuples Finsupp Telescope
variable {I B A M N : Type} [Ring A] [AddCommGroup M] [AddCommGroup N]
    {D : DGA A} {L : Shape D} {h : I → ℕ} {n m k r : ℕ}
    {X : Matrix L h} {W : Left L M} {l : List B} {i : I}

variable {lev : I → ℕ} {c : ℕ}

def far (M : Type) [AddCommGroup M] (lev : I → ℕ) (n : ℕ) :=
  over M (fun i => n ≤ lev i)

lemma far_iff {x : I →₀ M} : x ∈ far M lev n ↔ ∀ i, lev i < n → x i = 0 := by
  constructor
  · intro e i h
    exact e i (Nat.not_le.mpr h)
  · intro e i h
    exact e i (Nat.lt_of_not_ge h)

lemma far_mono (a : n ≤ m) : far M lev m ≤ far M lev n :=
  fun _ e => far_iff.mpr fun i u => far_iff.mp e i (u.trans_le a)

lemma far_sub {x y : I →₀ M} :
    x-y ∈ far M lev n ↔ ∀ i, lev i < n → x i = y i := by
  simp only [far_iff,Finsupp.sub_apply,sub_eq_zero]

lemma far_step (X : Matrix L h) (W : Left L M) (w : Nearby X lev c)
    {x : I →₀ M} (e : x ∈ far M lev (n+c)) : W.run X x ∈ far M lev n := by
  apply over_image e
  intro i t z
  rw [W.run_single]
  apply AddSubgroup.add_mem
  · apply over_one
    exact (Nat.le_add_right _ _).trans t
  rw [over_iff]
  intro j u
  have e : j ∈ (X.row i).support := by
    apply mem_support_iff.mpr
    intro a
    exact mem_support_iff.mp u (by rw [W.attach_apply,a,map_zero,AddMonoidHom.zero_apply])
  exact Nat.le_of_add_le_add_right (t.trans (w _ _ e).1)

def level (lev : I → ℕ) (p : All B I) := lev p.2

def time (lev : I → ℕ) (p : Index B I) := lev p.2

lemma row_nearby (B : Type) (u : Nearby X lev c) : Nearby (matrix X B) (level lev) c := by
  rintro ⟨l,i⟩
  change ∀ j∈(row X (l,i)).support, Near c (lev i) (level lev j)
  refine (over_iff (P:=fun j => Near c (lev i) (level (B:=B) lev j)) (x:=row X (l,i))).mp ?_
  rw [row]
  dsimp only
  apply AddSubgroup.add_mem
  · apply face_mem
    intro t _
    rw [line_one]
    apply over_one
    exact Near.self _ _
  · rw [sign_natural]
    apply sign_mem
    apply each_mem
    intro j hj
    rw [line_one]
    apply over_one
    exact u _ _ hj

lemma cuts_nearby (B : Type) (u : Nearby X lev c) : Nearby (resolved X B) (time lev) c := by
  intro p q v
  apply row_nearby B u (embed p) (embed q)
  apply mem_remove.mp
  change q ∈ (-remove (row X (embed p))).support at v
  rwa [support_neg] at v

end HaefligerThurston.Cut
