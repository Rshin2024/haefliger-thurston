import BridgeCompareCost

/-! Two kinds of labels in the local mapping cone. -/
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

variable {Y : Matrix (shape G) l} {b' : Mark Y} {A : Contraction b'}
    (L' : R.Local A V p) (room : R.Room p)


def united (V : Tags J) : Tags (Option J) where
  ok k j := match j with
    | none => True
    | some b => V.ok k b
  mono := by
    rintro k q (_|i) t e
    · exact trivial
    · exact V.mono t e

def fresh : Option J → Bool
  | none => false
  | some _ => true

lemma suspend_atom (e : R.centered V l k n y') :
    R.slot (united V) (rank l) fresh k true (n+1) (suspend y') := by
  obtain ⟨i,a,m,t,w,e,rfl⟩ := e
  exact ⟨some i,a,m,t,w,by rw [rank];omega,suspend_val ..⟩

lemma suspend_batch (e : R.batch V l (fun _ => true) k true n y') :
    R.batch (united V) (rank l) fresh k true (n+1) (suspend y') :=
  Terms.change e _ (fun _ => suspend_atom)

lemma ground_batch (V : Tags J) (l : J → ℕ) (e : R.small k n z) :
    R.batch (united V) (rank l) fresh k true n (ground J z) :=
  Terms.change e _ fun x v => ⟨none,x,n,trivial,v,Nat.zero_add _,rfl⟩

lemma word.zsmul_ground (e : R.word k d true n z) (q : V.ok k j) (t : l j = 0) :
    R.batch (united V) (rank l) fresh k true (n+1)
      (eps G z • suspend (Tensor.node G j)) := by
  cases n with
  | zero =>
    obtain ⟨_,_,s,e,_,rfl⟩ := e
    obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp e
    rw [eps_point,one_zsmul]
    apply single_batch
    have h := suspend_atom (show R.centered V l k (l j) (Tensor.node G j) from slot.node q)
    rwa [t] at h
  | succ n =>
    rw [supported_eps e.level,zero_smul]
    exact Terms.empty

def correctionCost (p : ℕ) := 3*(p+1)+4

namespace Local
include L' room

lemma differential_bound {j : Option J} (e : rank l j ≤ p) (t : (united V).ok k j) :
    R.batch (united V) (rank l) fresh (k+correctionCost p) true (rank l j-1)
      ((coneMatrix b').row j) := by
  cases j with
  | none => exact Terms.empty
  | some j =>
    rw [rank] at e
    have v : l j ≤ p := by omega
    have g := ground_batch V l (L'.entries room k j v t)
    have q := L'.row_one v (k:=k) (j:=j) t
    change R.batch _ _ _ _ _ (l j+1-1) (Bridge.boundary Y (some j))
    rw [Bridge.boundary,Nat.add_sub_cancel]
    by_cases a : l j=0
    · rw [zero_row Y a,map_zero,sub_zero]
      exact g.inc (by unfold correctionCost;omega)
    have w := suspend_batch q
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr a)] at w
    have c := g.sub (w.inc (by omega))
    exact c.inc (by unfold correctionCost;omega)

end Local
end Scale
end HaefligerThurston.Wall.Tuples.Bridge
