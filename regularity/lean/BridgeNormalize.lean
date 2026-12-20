import BridgeDistance

/-! Translating to a selected center, then translating the answer
back. Keep the fine test on every fine input. -/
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


lemma normalize {a c : G} (g : R.Good k f false L) (b : a ∈ L)
    (u : R.near k false a c) (e : atom L n z) :
    R.word (k+3) f true n (z * simplex [c⁻¹]) := by
  have r := R.inv (R.self (R.symm u))
  rw [show z * simplex [c⁻¹] = induced (fun x => x*c⁻¹) z from product_right ..]
  refine ⟨(fun x => x*c⁻¹) '' L,⟨?_,?_⟩,Coords.pushed_atom (fun _ w => ⟨_,w,rfl⟩) e⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact up (Scale.right (up (g.close _ hx _ hy)) r)
  · rintro _ _ ⟨x,hx,rfl⟩
    exact ratio (trans (R.weak (g.close x hx _ b)) u)

lemma shift_out (e : R.near k true a a) (u : R.batch V l η k true n y') :
    R.batch V l η (k+1) false n (Coords.shift a y') := by
  apply Terms.enlarge _ (R.price.mono (Nat.le_succ _))
  apply Terms.change u
  rintro _ ⟨j,b,m,c,t,d,rfl⟩
  rw [Coords.shift,act_single]
  exact ⟨_,_,m,V.mono (Nat.le_succ _) c,t.right e,d,rfl⟩

lemma column (h : I → ℕ) (a : S.ok k i) (u : R.batch V l η k false n y') :
    R.bulk S V h l η k (h i+n) (col i y') := by
  apply Terms.change u
  rintro _ ⟨j,b,m,c,t,d,rfl⟩
  exact ⟨(i,j),_,m,⟨a,c⟩,t,by dsimp [ht];omega,col_single _ _ _⟩

def moved (k r : ℕ) := k+r+5+r+1

namespace Sweep
variable (vv : Sweep W R V η p r) (uu : R.bulk S V h l η k n w) (e : n ≤ p)
include vv uu e

lemma centered_atom (q : t ∈ (pack w).support) :
    R.bulk S V h l η (moved k r) (n+1)
      (W.basedAt h w (atomOf t)) := by
  have b := vv.center uu e q
  obtain ⟨⟨i,j⟩,_,m,⟨gi,gj⟩,⟨U,g,z,hz,a,rfl⟩,d,y⟩ := entry_good uu q
  dsimp [ht] at d
  have f := (recognized y).2
  have u := normalize (g.inc (show k ≤ k+r+2 by omega))
    (a _ (f ▸ first_entry t)) b (n:=m) (z:=simplex z) ⟨z,hz,a,rfl⟩
  let c := anchor (d0 h Y) w t
  have j' : R.slot V l η (k+r+5) true (l j+m) (Coords.shift c⁻¹ (single j (simplex z))) := by
    rw [Coords.shift,act_single]
    exact ⟨_,_,_,V.mono (by omega) gj,u,rfl,rfl⟩
  have t' := vv.localize (by omega) j'
  have out := shift_out (R.mono (show k+r+2 ≤ k+r+5+r by omega) (R.self (R.symm b))) t'
  rw [Acyclic.basedAt,color_val,y,←col_single,Acyclic.start_col,Acyclic.move_eq]
  rw [show n+1=h i+(l j+m+1) by omega]
  exact Terms.signed (column h (S.mono (by omega) gi) out) _

end Sweep
end Scale
end HaefligerThurston.Wall.Tuples.Bridge
