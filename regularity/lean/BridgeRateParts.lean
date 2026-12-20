import BridgeUniformCost

/-! The two quantitative components of a cone chain. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {m n k p r q v : ℕ} {i : I} {j : J}
     {d f : Bool}

namespace Scale
variable {R : Scale G} {z y : Normal G} {o : Bool}
    {L T : Set G}

variable {x x' : Col I G} {y' : Col J G} {S : Tags I} {V : Tags J}
    {τ : I → Bool} {η : J → Bool}

open Relative
variable {Y : Matrix (shape G) l} {W : Acyclic Y} {w : Col (I × J) G}
    {t s : Pin (I × J) G}

variable {g : I × J → Col (I × J) G}

variable {X : Matrix (shape G) h} {b' : Mark Y} {A : Contraction b'}
    (lcl : R.Local A V p) (room : R.Room p)
    (prior : R.Rows S h (fun _ => false) X.row p 0)

abbrev Before (R : Scale G) (S : Tags I) (h : I → ℕ) (k n : ℕ) :=
  R.batch S h (fun _ => false) k false n

abbrev After (R : Scale G) (S : Tags I) (V : Tags J) (h : I → ℕ) (l : J → ℕ) (k n : ℕ) :=
  R.batch (joint S V) (ht h l) (fun _ => true) k false n

lemma into_old (V : Tags J) (l : J → ℕ) (a : R.Before S h k n x) :
    R.Big S V h l k n (Bridge.prior J x) :=
  unrestricted (old_insert l V a)

lemma into_new (a : R.After S V h l k n w) :
    R.Big S V h l k (n+1) (target h w) := by
  apply Terms.enlarge _ (le_of_eq (mul_one _))
  apply Terms.map a
  rintro _ ⟨⟨i,j⟩,z,m,⟨f,g⟩,w,q,rfl⟩
  rw [target_single]
  dsimp only [ht] at q
  exact (Terms.single ⟨(i,some j),z,m,⟨f,g⟩,w,by dsimp [ht,rank];omega,rfl⟩).signed _

lemma out_old {z : Col (I × Option J) G} (a : R.Big S V h l k n z) :
    R.Before S h k n (back z) := by
  apply Terms.enlarge _ (le_of_eq (mul_one _))
  apply Terms.map a
  rintro _ ⟨⟨i,_|j⟩,z,m,⟨f,g⟩,w,q,rfl⟩
  · rw [back_none]
    exact Terms.single ⟨i,z,m,f,w,by simpa only [ht,rank,Nat.add_zero] using q,rfl⟩
  · rw [back_some];exact Terms.empty

lemma out_new {z : Col (I × Option J) G} (a : R.Big S V h l k n z) :
    R.After S V h l k (n-1) (forth h z) := by
  apply Terms.enlarge _ (le_of_eq (mul_one _))
  apply Terms.map a
  rintro _ ⟨⟨i,_|j⟩,z,m,⟨f,g⟩,w,q,rfl⟩
  · rw [forth_none];exact Terms.empty
  · rw [forth_some]
    dsimp only [ht,rank] at q
    exact (Terms.single ⟨(i,j),z,m,⟨f,g⟩,w,by dsimp [ht];omega,rfl⟩).signed _

end Scale
end HaefligerThurston.Wall.Tuples.Bridge
