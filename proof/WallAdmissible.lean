import WallRelativeKernel

/-! Conditions for a partial row lift. Each assertion about flatness
or projection only concerns total heights below the current stage. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {G B I J : Type} [Monoid G] [Monoid B]
    {h : I → ℕ} {l : J → ℕ} {n m r k q p : ℕ}
    {X : Matrix (shape G) l} {Y : Matrix (shape B) h}
    {φ : Map (shape G) (shape B)}

namespace Relative
variable {U V : Type} [AddCommGroup U] [AddCommGroup V]
    {x : Col (I × J) G} {z : Col J G} {y : Col I B} {i : I} {j : J}
    (b : Relative φ X)

variable {g : I × J → Col (I × J) G}


def Below (h : I → ℕ) (X : Matrix (shape G) l) (g : I × J → Col (I × J) G) :=
  ∀ t, g t - front h X t ∈ low (Normal G) (old h) (old h t)

def Tracks (b : Relative φ X) (Y : Matrix (shape B) h)
    (g : I × J → Col (I × J) G) (r : ℕ) :=
  ∀ t, ht h l t < r → b.drop (g t) = Y.d (b.drop (node G t))

structure Admissible (b : Relative φ X) (Y : Matrix (shape B) h)
    (g : I × J → Col (I × J) G) (r : ℕ) : Prop where
  dec : Decreases (ht h l) g
  wt : Weights (shape G) (ht h l) g
  prior : Below h X g
  flat : Flat (ringData G) (ht h l) g r
  projects : b.Tracks Y g r

def run (h : I → ℕ) (l : J → ℕ) (g : I × J → Col (I × J) G) :=
  total (ringData G) (ht h l) g

lemma prior_run (d : Below h X g) (a : x ∈ low (Normal G) (old h) (n+1)) :
    run h l g x - d0 h X x ∈ low (Normal G) (old h) n := by
  change (run h l g - d0 h X) x ∈ _
  apply column_mem
  intro i u
  rw [AddMonoidHom.sub_apply,run,d0,total_single,total_single,add_sub_add_left_eq_sub,
    ←map_sub]
  exact low_mono (Nat.le_of_lt_succ (low_iff.mp a _ u)) (act_low _ (d i))

lemma run_old (d : Below h X g) (a : x ∈ low (Normal G) (old h) n) :
    run h l g x ∈ low (Normal G) (old h) n := by
  have u := prior_run d (low_mono (Nat.le_succ _) a)
  simpa only [sub_add_cancel] using AddSubgroup.add_mem _ u (d0_old h X a)

variable {b}

lemma Tracks.pass (v : b.Tracks Y g r) (a : x ∈ low (Normal G) (ht h l) r) :
    b.drop (run h l g x) = Y.d (b.drop x) := by
  apply column_eq (b.drop.comp (run h l g)) (Y.d.comp b.drop)
  rintro ⟨i,j⟩ t
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,run,total_single,map_add,
    drop_right,v _ (low_iff.mp a _ t),node]
  by_cases e : j=b.root.at0
  · subst j
    rw [drop_point,drop_point,drop_point,map_one,Matrix.d,total_basis,total_single]
    simp only [ht,b.root.low0,Nat.add_zero]
    congr 2
    exact (sign_natural _ φ.f.toAddMonoidHom _).trans (congrArg (sign _ _) (φ.chain _).symm)
  · rw [drop_away _ _ e,drop_away _ _ e,drop_away _ _ e,map_zero,map_zero,add_zero]

end Relative
end HaefligerThurston.Wall.Tuples
