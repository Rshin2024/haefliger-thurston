import BridgeRepairCost

/-! The leading terms of the old and new basis columns. -/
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


abbrev Big (R : Scale G) (S : Tags I) (V : Tags J) (h : I → ℕ) (l : J → ℕ) :=
  R.bulk S (united V) h (rank l) fresh

abbrev prescription (R : Scale G) (S : Tags I) (V : Tags J) (h : I → ℕ) (l : J → ℕ) :=
  R.Rows (joint S (united V)) (ht h (rank l)) (mixed fresh)

lemma old_insert (l : J → ℕ) (V : Tags J) (a : R.batch S h (fun _ => false) k false n x) :
    R.batch (limit (joint S (united V)) (mixed fresh) false)
      (ht h (rank l)) (mixed fresh) k false n (insertAt none x) := by
  apply Terms.change a
  rintro _ ⟨i,g,m,t,u,v,rfl⟩
  exact ⟨(i,none),g,m,⟨⟨t,trivial⟩,by simp [mixed,fresh]⟩,u,
    by simpa only [ht,rank,Nat.add_zero] using v,insert_single ..⟩

namespace Local

include lcl room
lemma leading (u : S.ok k i) (a : V.ok k j) (t : h i+(l j+1) ≤ p) :
    R.Big S V h l (k+correctionCost p) (h i+l j)
      (front h (coneMatrix b') (i,some j)) := by
  have g := lcl.differential_bound room (j:=some j) (k:=k)
    (show rank l (some j) ≤ p by rw [rank];omega) a
  rw [rank,Nat.add_sub_cancel] at g
  exact Terms.signed (column h (S.mono (Nat.le_add_right _ _) u) g.ordinary) _

include prior
lemma trial : R.prescription S V h l (Acyclic.trial (coneMatrix b') X none) p
    (correctionCost p) := by
  rintro k ⟨i,_|j⟩ e ⟨a,c⟩
  · dsimp only [Acyclic.trial,ht,rank,mixed,fresh] at e ⊢
    simp only [ite_true,Nat.add_zero] at e ⊢
    have t := prior k i e a
    exact (old_insert l V (unrestricted t)).inc (by omega)
  · change h i+(l j+1) ≤ p at e
    rw [Acyclic.trial,ite_eq_right (by simp)]
    change R.batch (limit _ _ true) _ _ _ _ (h i+(l j+1)-1) _
    rw [show h i+(l j+1)-1=h i+l j by omega]
    exact grant (lcl.leading room a c e)

end Local
end Scale
end HaefligerThurston.Wall.Tuples.Bridge
