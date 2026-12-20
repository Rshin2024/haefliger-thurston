import WallUniform

/-! Change from a strided sequence of radii to the original sequence
without changing the resolution or its generators. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {G B I J : Type} [Monoid G] [Monoid B]
    {h : I → ℕ} {l : J → ℕ} {n m r k q p : ℕ}
    {X : Matrix (shape G) l} {Y : Matrix (shape B) h}
    {φ : Map (shape G) (shape B)}

variable {M t w v a d : ℕ} {S : Test I B} {T : Test J G}

namespace Test
open Pool
variable {x : Col I B} {C : Cluster B}


structure Grid (S : Test I B) (C : Cluster B) (d : ℕ) : Prop where
  pos : 0 < d
  equiv : ∀ k U, S.cloud.good k U ↔ C.good (d*k) U

def bucket (d k : ℕ) := k/d+1

lemma bucket_mono (d : ℕ) : Monotone (bucket d) :=
  fun _ _ u => Nat.succ_le_succ (Nat.div_le_div_right u)

lemma bucket_le (k d : ℕ) : d*bucket d k ≤ k+d := by
  rw [bucket,Nat.mul_succ]
  exact Nat.add_le_add_right (Nat.mul_div_le _ _) _

lemma le_bucket (a : 0 < d) (k : ℕ) : k ≤ d*bucket d k := by
  rw [bucket,Nat.mul_succ]
  have t := Nat.mod_lt k a
  have l := Nat.mod_add_div k d
  omega

def spread (d p t : ℕ) := d+d*t+p+t+1

lemma spread_le (d p t k : ℕ) :
    d*(bucket d k+t) ≤ k+spread d p t := by
  rw [Nat.mul_add,spread]
  have := bucket_le k d
  omega

lemma new_bucket (d p t k : ℕ) (a : 0<d) :
    bucket d k+t ≤ bucket d (k+spread d p t) := by
  apply Nat.le_of_mul_le_mul_left _ a
  exact (spread_le _ _ _ _).trans (le_bucket a _)

def labels (S : Test I B) (h : I → ℕ) (p d : ℕ) : Labels h p where
  ok k i := h i ≤ p ∧ S.label (bucket d k) i
  weaken e u := ⟨u.1,S.weaken (bucket_mono d e) u.2⟩
  height u := u.1

namespace Grid
variable (e : S.Grid C d)
include e

lemma recover (a : (C.pool (poly M)).packet (S.labels h p d) k x)
    (z : x ∈ graded (shape B) h n) :
    S.list h (bucket d k) n (allowance M k) x := by
  rw [←slicer_id z,←Nat.mul_one (allowance M k)]
  apply Terms.map a
  rintro _ ⟨i,_,v,⟨U,j,u,_,l,f,w,rfl⟩,rfl⟩
  rw [slicer,diag_single,slice_simplex]
  split
  · exact Terms.single ⟨i,_,j,v.2,⟨U,(e.equiv _ _).mpr
      (C.weaken (le_bucket e.pos _) u),l,f,w,rfl⟩,by omega,rfl⟩
  · rw [single_zero];exact Terms.empty

end Grid
end Test
end HaefligerThurston.Wall.Tuples
