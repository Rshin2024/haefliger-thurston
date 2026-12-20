import FiniteDirect.Order
import FiniteDirect.RankOneRow
import FiniteDirect.LiftFrameSquare

/-!
# Identity and reverse edges in the fat realization

The repeated-vertex triangles are actual 2-simplices here. Their
boundary relations give the unit and inverse in the fundamental groupoid.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.RankOne
open scoped Topology unitInterval

variable {n m : ℕ} {o : Framed n}

lemma mark_injective : Function.Injective (mark (n:=n)) := by
  intro s t h
  exact (row_mark s).symm.trans ((congrArg row h).trans (row_mark t))

lemma side_piece (s : FramedString n m) {i j : IX m} (h : i < j)
    (v : FramedString n 1) (e : mark (ReadCut.restrict (two i j) s) = mark v) (t : I) :
    side s i j t = side v 0 1 t := by
  have k : side s i j = side (ReadCut.restrict (two i j) s) 0 1 :=
    side_restrict s (two_strict h) 0 1
  exact (congrArg (fun p => p t) k).trans
    (congrArg (fun a => side a 0 1 t) (mark_injective e))

lemma identity_side (v : Label n) :
    (side (frozen v 1) 0 1).Homotopic (Path.refl (showV v)) := by
  let w := frozen v 2
  have a (i j : IX 2) (h : i < j) : side w i j = side (frozen v 1) 0 1 :=
    Path.ext (funext fun t => side_piece w h (frozen v 1) rfl t)
  apply LiftFrame.idempotent
  have e := side_triangle w 0 1 2
  rw [a 0 1 (by decide),a 1 2 (by decide),a 0 2 (by decide)] at e
  exact e

def rev (s : FramedString n 1) := ReadCut.restrict (two (m:=1) 1 0) s

lemma rev_triangle (s : FramedString n 1) :
    ((side s 0 1).trans (side (rev s) 0 1)).Homotopic (Path.refl (showV (label s 0))) := by
  let w := ReadCut.restrict (fun i : IX 2 => if i = 1 then 1 else 0) s
  have a : side w 0 1 = side s 0 1 :=
    Path.ext (funext fun t => side_piece w (by decide : (0 : IX 2)<1) s rfl t)
  have b : side w 1 2 = side (rev s) 0 1 :=
    Path.ext (funext fun t => side_piece w (by decide : (1 : IX 2)<2) (rev s) rfl t)
  have c : side w 0 2 = side (frozen (label s 0) 1) 0 1 :=
    Path.ext (funext fun t => side_piece w (by decide : (0 : IX 2)<2)
      (frozen (label s 0) 1) (Prod.ext (s.str.property.identity 0) rfl) t)
  have h := side_triangle w 0 1 2
  rw [a,b,c] at h
  exact h.trans (identity_side _)

namespace Connector

variable {C : Connector o}

lemma frozen_respects (C : Connector o) (v : Label n) : C.Respects (frozen v 1) :=
  ((Path.Homotopic.refl _).hcomp (identity_side v)).trans (Path.Homotopic.trans_refl _)

lemma reverse {s : FramedString n 1} (h : C.Respects s) : C.Respects (rev s) := by
  unfold Respects at h ⊢
  exact (h.symm.hcomp (.refl _)).trans ((Path.Homotopic.trans_assoc _ _ _).trans
    (((Path.Homotopic.refl _).hcomp (rev_triangle s)).trans (Path.Homotopic.trans_refl _)))

omit [FiniteDirect.Regularity] in
private lemma carry {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {o : Y} {b c : X → Y} (p : ∀ x, Path o (b x)) (r : ∀ x, Path (b x) (c x))
    (q : ∀ x, Path o (c x))
    (hp : Continuous (fun z : X × I => p z.1 z.2))
    (hr : Continuous (fun z : X × I => r z.1 z.2))
    (hq : Continuous (fun z : X × I => q z.1 z.2))
    {x y : X} (h : Joined x y) (e : ((p y).trans (r y)).Homotopic (q y)) :
    ((p x).trans (r x)).Homotopic (q x) := by
  obtain ⟨g⟩ := h
  let a (x : X) := (p x).trans (r x)
  have ha : Continuous (fun z : X × I => a z.1 z.2) :=
    Path.trans_continuous_family p hp r hr
  have t : (a (g 1)).Homotopic (q (g 1)) := by rw [g.target]; exact e
  have k := parallel (y:=fun s => c (g s)) (fun s => a (g s)) (fun s => q (g s))
    (ha.comp (g.continuous.prodMap continuous_id))
    (hq.comp (g.continuous.prodMap continuous_id)) t
  rw [g.source] at k
  exact k

lemma move {p q : Mark n} (h : Joined p q) (e : C.Respects (row q)) :
    C.Respects (row p) :=
  carry (X:=Mark n) (o:=o) (b:=fun t => showV (label (row t) 0))
    (c:=fun t => showV (label (row t) 1)) (fun t => C.path (label (row t) 0))
    (fun t => side (row t) 0 1) (fun t => C.path (label (row t) 1))
    (C.cont.comp ((row_label_cont 0).prodMap continuous_id)) (row_edge_cont n)
    (C.cont.comp ((row_label_cont 1).prodMap continuous_id)) h e

end Connector
end FiniteOrderTools.FiniteGerms.RankOne
