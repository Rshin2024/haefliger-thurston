import BridgeZones

/-! Bound the distance to a selected center before any correction
is applied. -/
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


structure Sweep (W : Acyclic Y) (R : Scale G) (V : Tags J)
    (η : J → Bool) (p r : ℕ) : Prop where
  row : ∀ {k j}, l j ≤ p → V.ok k j →
    R.batch V l η (k+r) true (l j-1) (Y.row j)
  localize : ∀ {k n y}, n ≤ p → R.slot V l η k true n y →
    R.batch V l η (k+r) true (n+1) (W.op y)

theorem Local.sweep {m : Mark Y} {A : Contraction m}
    (b : R.Local A V p) (g : R.Room p) :
    Sweep (localData A) R (united V) fresh p (correctionCost p) :=
  ⟨fun t z => b.differential_bound g t z,fun t z => b.contraction_bound g t z⟩

namespace Sweep
variable (vv : Sweep W R V η p r) (uu : R.bulk S V h l η k n w) (e : n ≤ p)
include vv uu e

lemma edge_close (q : link (d0 h Y) w t s) :
    R.near (k+r+1) false (first t) (first s) := by
  obtain ⟨i,_,m,ok,⟨U,c,z,e',g,rfl⟩,d,y⟩ := entry_good uu q.1
  obtain ⟨a,b⟩ := recognized y
  have b' : first t ∈ U := g _ (b ▸ first_entry t)
  have l' : l i.2 ≤ p := by dsimp [ht] at d;omega
  have p' := vv.row l' ok.2
  have f := front_zone i.1 i.2 (fun j hj =>
    R.mono (Nat.le_add_right k r) (R.weak (c.close _ b' _ hj))) (n:=m)
    (z:=simplex z) ⟨z,e',g,rfl⟩ p'
  have s' := q.2
  rw [y,←col_single,d0_col] at s'
  exact full_mem (sign_mem (h i.1) f) s'

lemma lift_path (q : Walk (link (d0 h Y) w) t s m) :
    Walk (R.near (k+r+1) false) (first t) (first s) m := by
  induction q with
  | nil => exact Walk.nil _
  | next f _ ih => exact Walk.next (f.imp (vv.edge_close uu e) (vv.edge_close uu e)) ih

theorem center (q : t ∈ (pack w).support) :
    R.near (k+r+2) false (first t) (anchor (d0 h Y) w t) := by
  obtain ⟨_,m,d,f⟩ := nearby (d0 h Y) t q
  have t' : (pack w).support.card ≤ R.price.w (k+r+1) :=
    (count uu).trans (R.price.mono (by omega))
  exact R.path (by omega : m ≤ 2*R.price.w (k+r+1)+2)
    (R.mono (by omega) (entry_actor uu q)) (vv.lift_path uu e f)

end Sweep
end Scale
end HaefligerThurston.Wall.Tuples.Bridge
