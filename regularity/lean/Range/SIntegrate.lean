import Range.SAggregate
import Range.SVanishRoot
import Range.PResult

/-! # Evaluating the finite system at the single lower staircase -/
noncomputable section
namespace HTRange.S

open FiniteOrderTools.Placement.Linear
variable {p B n d : ℕ}

theorem integrate_descent (S : System p B) (V : Descent S)
    (top : ∀ s : Cell p B (p+1), (S.D s.val).A)
    (htop : ∀ s, top s ∈ (S.D s.val).grade (p+1))
    (t0 : Cell p B p) (y : (S.D t0.val).A) (hy : y ∈ (S.D t0.val).grade p)
    (h : ∀ t : Cell p B p, incoming S top t -
      sendTo (fun t : Cell p B p => (S.D t.val).A) t0 y t ∈ S.mixed t.val) :
    V.op t0.val y ∈ S.Y.complex.bounds p := by
  refine integrate S V.op ?_ (fun s _ hx => V.op_d s hx) ?_ top htop t0 y hy h
  · intro s x hx
    have e := V.op_grade s.val (x := x)
    rw [s.property] at e
    exact e hx
  · intro t x hx hm
    have e := V.op_vanish t.val t.property.le (x := x)
    rw [t.property] at e
    exact e hx hm

namespace Bundle

variable {g : Grid p n d B} {M : Marks} {z : Seeds n (d+1) p M} (b : Bundle g z)
    {hg : g.Good} {hB : 0 < B} (A : Masks hg hB) (V : Descent (diagram A M))

def initial (hg : g.Good) (hb : 2 ≤ B) :
    Space (r := d+1) g M (stair_shape p B hb) :=
  rootLabel b hg _ (stair_mem p B hb)


theorem initial_grade (hg : g.Good) (hb : 2 ≤ B) :
    b.initial hg hb ∈ (Z n (d+1) M (g.K (stair_shape p B hb).val.slots)).grade p :=
  (zKeep n (d+1) M (root_split hg _)).grade (b.label_grade _)

theorem bounded (hp : 0 < p) (hb : 2 ≤ B) (hz : Moore (Y n (d+1) M Set.univ) z) :
    V.op (stair_shape p B hb).val (b.initial hg hb) ∈
      (Z n (d+1) M Set.univ).complex.bounds p :=
  integrate_descent (diagram A M) V b.top b.top_grade (stair_shape p B hb)
    (b.initial hg hb) (b.initial_grade hg hb) (b.aggregate A hp hb hz)

theorem bounded_point (hp : 0 < p) (hb : 2 ≤ B) (hz : Moore (Y n (d+1) M Set.univ) z) :
    V.U (Flag.point (stair_shape p B hb).val) (b.initial hg hb) ∈
      (Z n (d+1) M Set.univ).complex.bounds p := by
  cases p with
  | zero => exact False.elim ((Nat.lt_irrefl _) hp)
  | succ k =>
    have h := b.bounded A V hp hb hz
    have e := V.op_moore (stair_shape (k+1) B hb) (x := b.initial hg hb)
      (b.label_root_face hg hb hz _ (stair_shape_V _ _ _))
    exact Eq.mp (congrArg (fun x => x ∈ (Z n (d+1) M Set.univ).complex.bounds (k+1)) e) h

end Bundle
end HTRange.S

