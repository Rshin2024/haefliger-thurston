import BridgeNormalize

/-! One old-height sweep on a whole chain. -/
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


theorem Sweep.bound (a : Sweep W R V η p r)
    (u : R.bulk S V h l η k n w) (e : n ≤ p) :
    R.bulk S V h l η (moved k r+1) (n+1) (W.basedAt h w w) := by
  have x := active_map (m:=R.price.w (moved k r)) pure_slot u (W.basedAt h w)
    (Q:=R.slot (joint S V) (ht h l) (mixed η) (moved k r) false (n+1))
    (fun _ t _ => a.centered_atom u e t)
  have t : k ≤ moved k r := by unfold moved;omega
  exact (x.relax (fun _ u => u.inc (Nat.le_succ _))).enlarge
    ((Nat.mul_le_mul_right _ (R.price.mono t)).trans (R.price.times _))

def limit (S : Tags I) (τ : I → Bool) (d : Bool) : Tags I where
  ok k i := S.ok k i ∧ (τ i = true → d = true)
  mono e a := ⟨S.mono e a.1,a.2⟩

def Rows (R : Scale G) (S : Tags I) (h : I → ℕ) (τ : I → Bool)
    (g : I → Col I G) (p r : ℕ) :=
  ∀ k i, h i ≤ p → S.ok k i →
    R.batch (limit S τ (τ i)) h τ (k+r) false (h i-1) (g i)

lemma relax_labels {S' : Tags I} (v : ∀ i, S.ok k i → S'.ok k i)
    (u : R.batch S h τ k o n x) : R.batch S' h τ k o n x := by
  apply Terms.relax u
  rintro _ ⟨i,a,j,e,t,w,rfl⟩
  exact ⟨i,a,j,v _ e,t,w,rfl⟩

lemma unrestricted (u : R.batch (limit S τ d) h τ k o n x) :
    R.batch S h τ k o n x := relax_labels (S:=limit S τ d) (fun _ e => e.1) u

lemma grant (u : R.batch S h τ k o n x) :
    R.batch (limit S τ true) h τ k o n x := relax_labels (fun _ e => ⟨e,fun _ => rfl⟩) u

end Scale
end HaefligerThurston.Wall.Tuples.Bridge
