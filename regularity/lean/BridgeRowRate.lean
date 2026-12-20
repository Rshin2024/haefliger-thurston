import BridgeSweep

/-! A differential row can only relax the diameter requirement
from fine to coarse, never tighten it. -/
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

open Relative
variable {Y : Matrix (shape G) l} {W : Acyclic Y} {w : Col (I × J) G}
    {t s : Pin (I × J) G}


lemma acted (a : R.batch (limit S τ d) h τ k false n x)
    (b : R.word k d false m z) (e : R.Room p) (t : n+m ≤ p) :
    R.batch S h τ (k+1) false (n+m) (Wall.act z x) := by
  apply Terms.enlarge _ ((Nat.mul_le_mul_left _ (e.available t k)).trans (R.price.times _))
  apply Terms.map a
  rintro _ ⟨i,y,q,c,u,w,rfl⟩
  rw [act_single]
  have q' : q+m ≤ n+m := by omega
  have f := u.mul (b.lower c.2)
  apply (f.enlarge (Nat.pow_le_pow_right (by decide) q')).change (singleAddHom i)
  exact fun _ hz => ⟨i,_,_,S.mono (Nat.le_succ _) c.1,hz,by omega,rfl⟩

lemma internal (b : R.slot S h τ k false n x) (e : R.Room p) (t : n ≤ p) :
    R.batch S h τ k false (n-1) (primary (ringData G) h x) := by
  obtain ⟨i,z,j,c,w,u,rfl⟩ := b
  rw [primary,diag_single,AddMonoidHom.comp_apply,sign_column]
  apply Terms.signed
  by_cases a : j = 0
  · subst j
    rw [(shape G).bottom w.level,single_zero]
    exact Terms.empty
  apply (w.boundary.enlarge (e.faces (by omega) k)).change (singleAddHom i)
  exact fun _ v => ⟨i,_,_,c,v,by omega,rfl⟩

namespace Rows
variable {g : I → Col I G} (c' : R.Rows S h τ g p r)
include c'

lemma single_d (a : Decreases h g) (b : R.slot S h τ k false n x)
    (e : R.Room p) (t : n ≤ p) :
    R.batch S h τ (k+r+2) false (n-1) (total (ringData G) h g x) := by
  rw [total,AddMonoidHom.add_apply]
  apply (batch.inc (internal b e t) (show k ≤ k+r+1 by omega)).add
  obtain ⟨i,z,j,s,w,u,rfl⟩ := b
  rw [extend_single]
  by_cases c : h i = 0
  · have p' := a i
    rw [c] at p'
    rw [low_zero p',map_zero]
    exact Terms.empty
  have f := acted (c' k i (by omega) s) (w.inc (Nat.le_add_right _ r)) e (by omega)
  rwa [show h i-1+j=n-1 by omega] at f

theorem many_d (a : Decreases h g) (b : R.batch S h τ k false n x)
    (e : R.Room p) (t : n ≤ p) :
    R.batch S h τ (k+r+3) false (n-1) (total (ringData G) h g x) :=
  b.map (by omega) _ (fun _ b => c'.single_d a b e t)

end Rows
end Scale
end HaefligerThurston.Wall.Tuples.Bridge
