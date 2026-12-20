import BridgeWordProduct

/-! Level bounds on lists of mixed old and new coefficient tuples. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {m n k p r q v : ℕ} {i : I} {j : J}
    {a b c u : G} {d f : Bool}

namespace Scale
variable {R : Scale G} {z y : Normal G} {o : Bool}
    {L T : Set G}

variable {x x' : Col I G} {y' : Col J G} {S : Tags I} {V : Tags J}
    {τ : I → Bool} {η : J → Bool}


lemma slot.grade (e : R.slot S h τ k o n x) : x ∈ graded (shape G) h n := by
  obtain ⟨i,a,t,b,v,c,rfl⟩ := e
  exact single_degree _ _ c v.level

lemma slot.inc (e : R.slot S h τ k o n x) (g : k ≤ r) :
    R.slot S h τ r o n x := by
  obtain ⟨i,a,t,b,v,c,rfl⟩ := e
  exact ⟨_,_,_,S.mono g b,v.inc g,c,rfl⟩

lemma slot.node {i : I} (e : S.ok k i) :
    R.slot S h τ k o (h i) (Tensor.node G i) :=
  ⟨i,1,0,e,R.point ..,rfl,rfl⟩

def batch (R : Scale G) (S : Tags I) (h : I → ℕ) (τ : I → Bool) (k : ℕ)
    (o : Bool) (n : ℕ) := Terms (R.slot S h τ k o n) (R.price.w k)

lemma single_batch (e : R.slot S h τ k o n x) : R.batch S h τ k o n x :=
  (Terms.single e).enlarge (R.price.one k)

lemma batch.inc (e : R.batch S h τ k o n x) (g : k ≤ r) : R.batch S h τ r o n x :=
  (Terms.relax e (fun _ t => slot.inc t g)).enlarge (R.price.mono g)

lemma batch.ordinary (e : R.batch S h τ k o n x) : R.batch S h τ k false n x := by
  apply Terms.relax e
  rintro _ ⟨i,a,t,b,v,c,rfl⟩
  exact ⟨_,_,_,b,v.ordinary,c,rfl⟩

lemma batch.sub (e : R.batch S h τ k o n x) (g : R.batch S h τ k o n x') :
    R.batch S h τ (k+1) o n (x-x') :=
  ((Terms.sub e g).relax (fun _ t => slot.inc t (Nat.le_succ _))).enlarge (R.price.plus _)

lemma batch.add (e : R.batch S h τ k o n x) (g : R.batch S h τ k o n x') :
    R.batch S h τ (k+1) o n (x+x') :=
  ((Terms.add e g).relax (fun _ t => slot.inc t (Nat.le_succ _))).enlarge (R.price.plus _)

lemma batch.map {o' : Bool} (e : R.batch S h τ k o n x) (l' : k ≤ r)
    (g : Col I G →+ Col J G)
    (a : ∀ y, R.slot S h τ k o n y → R.batch V l η r o' m (g y)) :
    R.batch V l η (r+1) o' m (g x) := by
  have t := Terms.map e g (m:=R.price.w r) (Q:=R.slot V l η r o' m) a
  exact (t.relax (fun _ u => u.inc (Nat.le_succ _))).enlarge
    ((Nat.mul_le_mul_right _ (R.price.mono l')).trans (R.price.times _))

end Scale
end HaefligerThurston.Wall.Tuples.Bridge
