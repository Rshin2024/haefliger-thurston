import FourierAgeRule
/-!
# Vertical centering keeps exactly one old center from the same column
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Age
open Finsupp hiding some
open Wall Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Bridge.Scale
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall.Tuples.Tensor Wall.Tuples.Relative

variable {G I J : Type} [Group G] {R : Scale G} {D k l₀ n m p r v : ℕ}
  {s t i : I} {j : J} {h : I → ℕ} {l : J → ℕ}
  {x : Col I G} {y : Col J G} {w : Col (I × J) G} {a : G} {U : Set G}
  {S : Tags I} {V : Tags J} {τ : I → Bool} {η : J → Bool}
  {X : Matrix (shape G) h} {Y : Matrix (shape G) l} {W : Acyclic Y}
  {g : I × J → Col (I × J) G} {u : Pin (I × J) G}

namespace Rule
variable {B : Rule R I D}

lemma Rows.differential {g : J → Col J G} {q : J → I}
    (e : B.Rows q V l g p v) (h : R.batch V l η k false n y)
    (a : y ∈ B.allowed q s k) (hn : n≤p) (hd : k+v+3≤D) :
    total (ringData G) l g y ∈ B.allowed q s (k+v+3) := by
  apply pin_mem
  intro t ht
  obtain ⟨hj,_,_,_,hu⟩ := (term_at pure_slot h ht).read
  have hl := List.length_pos_iff.mpr t.2.property.1
  have hf : atom {b | b∈t.2.val} (t.2.val.length-1) (simplex t.2.val) :=
    ⟨_,by omega,fun _ h => h,rfl⟩
  have hv {j : ℕ} (e : k≤j) : ∀ b∈{b | b∈t.2.val}, B.ok j s (q t.1) b :=
    fun b hb => B.mono e (full_mem a ht b hb)
  rw [atomOf,total_single,sign_column]
  apply AddSubgroup.add_mem
  · exact sign_mem _ (B.face (hv (by omega)) hf)
  · exact B.weaken (by omega : k+v+1≤k+v+3)
      (B.act (hv (by omega)) hf (e k t.1 (by omega) hj (by omega)))

lemma shift (e : B.ok k s i a) (d : k≤D) (h : R.batch V l η k true n y) :
    col i (Coords.shift a y) ∈ B.allowed Prod.fst s (k+1) := by
  apply Terms.mem h ((B.allowed Prod.fst s (k+1)).comap ((col i).comp (Coords.shift a)))
  rintro _ ⟨j,_,m,_,⟨A,hg,w,hw,hf,rfl⟩,_,rfl⟩
  rw [AddSubgroup.mem_comap,AddMonoidHom.comp_apply,Coords.shift,act_single,col_single]
  have c : atom {a} 0 (simplex [a]) := ⟨_,rfl,fun _ h => List.mem_singleton.mp h,rfl⟩
  exact B.product (fun _ h => (Set.mem_singleton_iff.mp h).symm ▸ e) c
    (V:=A) (fun u hu => B.fresh d (hg.localize rfl u hu) i)
    (m:=m) ⟨_,hw,hf,rfl⟩

lemma sweep (vv : Sweep W R V η p r) (u₀ : R.bulk S V h l η k n w) (e : n ≤ p)
    (ch : w ∈ B.allowed Prod.fst s k) (d : moved k r+1≤D) :
    W.basedAt h w w ∈ B.allowed Prod.fst s (moved k r+1) := by
  apply pin_mem
  intro t q
  have b := vv.center u₀ e q
  obtain ⟨⟨i,j⟩,_,m,⟨_,gj⟩,⟨U,g,z,hz,a,rfl⟩,deg,y⟩ := entry_good u₀ q
  dsimp [ht] at deg
  have f := (recognized y).2
  have u := Scale.normalize (g.inc (show k ≤ k+r+2 by omega))
    (a _ (f ▸ first_entry t)) b (n:=m) (z:=simplex z) ⟨z,hz,a,rfl⟩
  let c := anchor (d0 h Y) w t
  have j' : R.slot V l η (k+r+5) true (l j+m) (Coords.shift c⁻¹ (single j (simplex z))) := by
    rw [Coords.shift,act_single]
    exact ⟨_,_,_,V.mono (by omega) gj,u,rfl,rfl⟩
  have t' := vv.localize (by omega) j'
  obtain ⟨ht,eq,hc⟩ := original h Y q
  have v : B.ok k s i c := by
    have he : B.ok k s (site (d0 h Y) w t).1.1 c := full_mem ch ht _ hc
    rwa [eq,(recognized y).1] at he
  have out := shift (B.mono (by omega : k≤k+r+5+r) v) (by unfold moved at d;omega) t'
  rw [Acyclic.basedAt,color_val,y,←col_single,Acyclic.start_col,Acyclic.move_eq]
  exact B.weaken (Nat.le_succ _) (sign_mem _ out)

end Rule
end HaefligerThurston.Fourier.Tower.Age
