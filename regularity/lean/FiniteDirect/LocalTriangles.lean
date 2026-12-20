import FiniteDirect.LocalPrimitive
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# From small affine triangles to degree-two homology

Use all two-chains modulo three-boundaries for the coefficient group.
The formula for the cocycle therefore needs no choice of edge fillers.
-/
noncomputable section
namespace FiniteOrderTools.Local
open FiniteOrderTools.Summation

variable {G B E Y : Type} [Group G] [AddCommGroup B] [AddCommGroup E] [AddCommGroup Y]

def letter (x : G) : FreeAbelianGroup G := FreeAbelianGroup.of x - FreeAbelianGroup.of 1

def pieces (D : Scale G) (t : G → G → B) (b m : ℕ) : Set B :=
  {z | ∃ x ∈ D.U b m, ∃ y ∈ D.U b m, z = t x y}

/-- Y,B,E are the integral chain groups in degrees 3,2,1. The operator
readEdge sends an edge to its endpoint label minus the trivial label.
Only triangles within one scale have a required boundary formula. -/
structure Triangles (D : Scale G) (Y B E : Type)
    [AddCommGroup Y] [AddCommGroup B] [AddCommGroup E] where
  fill : Y →+ B
  d : B →+ E
  dd : ∀ w, d (fill w) = 0
  readEdge : E →+ FreeAbelianGroup G
  t : G → G → B
  left : ∀ x, t 1 x = 0
  right : ∀ x, t x 1 = 0
  unit : ∀ b m, (1:G) ∈ D.U b m
  boundary : ∀ b, ∃ m, ∀ x ∈ D.U b m, ∀ y ∈ D.U b m,
      readEdge (d (t x y)) = letter y - letter (x*y) + letter x
  tetra : ∀ b, ∃ m, ∀ x ∈ D.U b m, ∀ y ∈ D.U b m, ∀ z ∈ D.U b m,
    t x y + t (x*y) z - (t y z + t x (y*z)) ∈ fill.range
  straighten : ∀ v, d v = 0 → ∃ b, ∀ m,
    v ∈ fill.range ⊔ AddSubgroup.closure (pieces D t b m)
  refine : ∀ b m m', m ≤ m' → D.U b m' ⊆ D.U b m

namespace Triangles
variable {D : Scale G} (T : Triangles D Y B E)

def q : B →+ B ⧸ T.fill.range := QuotientAddGroup.mk' T.fill.range
def c (x y : G) := T.q (T.t x y)

lemma kills (v : B) : T.q v = 0 ↔ v ∈ T.fill.range :=
  QuotientAddGroup.eq_zero_iff _

theorem chart : D.Chart T.c := by
  constructor
  · intro x; rw [c,T.left,map_zero]
  · intro x; rw [c,T.right,map_zero]
  · intro b
    obtain ⟨m,hm⟩ := T.tetra b
    refine ⟨m, fun x hx y hy z hz => ?_⟩
    have v := (T.kills _).mpr (hm x hx y hy z hz)
    rw [map_sub,map_add,map_add,sub_eq_zero] at v
    exact v

/-- A homotopy of conjugation and the original triangles provides
the cochain for the automorphism of the germ extension. -/
structure Transport (α : MulAut D.K) where
  raw : G → G
  p : G → B
  acts : ∀ x : D.K, (α x).val = Filter.Germ.map raw x.val
  prism : ∀ b, ∃ m, ∀ x ∈ D.U b m, ∀ y ∈ D.U b m,
    T.t (raw x) (raw y) - T.t x y - (p y - p (x*y) + p x) ∈ T.fill.range

def asPrism (α : MulAut D.K) (P : T.Transport α) : Scale.Prism T.c α where
  raw := P.raw
  d x := -T.q (P.p x)
  acts := P.acts
  law b := by
    obtain ⟨m,hm⟩ := P.prism b
    refine ⟨m, fun x hx y hy => ?_⟩
    have v := (T.kills _).mpr (hm x hx y hy)
    rw [map_sub,sub_eq_zero,map_sub,map_add,map_sub] at v
    unfold c
    rw [v]
    abel

def measure (l : G → B ⧸ T.fill.range) : B →+ B ⧸ T.fill.range :=
  T.q + (FreeAbelianGroup.lift l).comp (T.readEdge.comp T.d)

lemma kill_boundaries (l : G → B ⧸ T.fill.range) :
    T.fill.range ≤ (T.measure l).ker := by
  rintro _ ⟨w,rfl⟩
  rw [AddMonoidHom.mem_ker, measure,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,
      AddMonoidHom.comp_apply, T.dd,map_zero,map_zero,add_zero,T.kills]
  exact ⟨w,rfl⟩

lemma kill_small (l : G → B ⧸ T.fill.range) (b : ℕ)
    (hl : ∃ m, ∀ x ∈ D.U b m, ∀ y ∈ D.U b m, l (x*y) = l x + l y + T.c x y) :
    ∃ m, AddSubgroup.closure (pieces D T.t b m) ≤ (T.measure l).ker := by
  obtain ⟨m,hm⟩ := hl
  obtain ⟨r,hr⟩ := T.boundary b
  have h1 := hm 1 (T.unit b m) 1 (T.unit b m)
  rw [mul_one,c,T.left,map_zero,add_zero] at h1
  have hz : l 1 = 0 := add_left_cancel (show l 1 + l 1 = l 1 + 0 by rw [add_zero];exact h1.symm)
  refine ⟨max r m, (AddSubgroup.closure_le _).mpr ?_⟩
  rintro _ ⟨x,hx,y,hy,rfl⟩
  have er := hr x (T.refine b r _ (le_max_left ..) hx) y (T.refine b r _ (le_max_left ..) hy)
  have em := hm x (T.refine b m _ (le_max_right ..) hx) y (T.refine b m _ (le_max_right ..) hy)
  change T.measure l (T.t x y) = 0
  rw [measure,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,er]
  simp only [letter,map_add,map_sub,FreeAbelianGroup.lift_apply_of,hz,em,c]
  abel

/-- Conditional degree-two theorem. The hypotheses on the geometry are
the chain model, scale and its finite factorizations, the base-group
replacement traces and the local prism data for their automorphisms. -/
theorem degree_two (W : D.Splitting) (F : Type) [Group F] (S : Set (MulAut D.K))
    (traces : ∀ l : Word D.K, val l = 1 → Nonempty (BaseTrace F S l))
    (transport : ∀ α ∈ S, Nonempty (T.Transport α)) :
    T.d.ker = T.fill.range := by
  apply le_antisymm
  · intro v hv
    have h := AddMonoidHom.mem_ker.mp hv
    obtain ⟨b,hb⟩ := T.straighten v h
    have prisms : ∀ α ∈ S, Nonempty (Scale.Prism T.c α) :=
      fun α hα => (transport α hα).map (T.asPrism α)
    let l := W.primitive T.c
    obtain ⟨m,hm⟩ := T.kill_small l b (W.local_primitive T.chart F S traces prisms b)
    have hm' : T.measure l v = 0 :=
      AddMonoidHom.mem_ker.mp (sup_le (T.kill_boundaries l) hm (hb m))
    rw [measure,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
        h,map_zero,map_zero,add_zero] at hm'
    exact (T.kills v).mp hm'
  · rintro _ ⟨w,rfl⟩
    exact AddMonoidHom.mem_ker.mpr (T.dd w)
end Triangles
end FiniteOrderTools.Local
