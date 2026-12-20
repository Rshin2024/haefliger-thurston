import FiniteDirect.SlotAction

/-! Constant conjugations on tails and the assembly homomorphism. -/
noncomputable section
open Filter
namespace FiniteOrderTools.Slots
open FiniteOrderTools.Summation FiniteOrderTools.Local

variable {G X : Type} [Group G] [MulAction G X] (D : Scale G)

def embed : G →* Tail G where
  toFun x := tail (fun _ => x)
  map_one' := rfl
  map_mul' _ _ := rfl

def Preserved : Prop :=
  ∀ (g : G) (x : D.K), embed g * x.val * (embed g)⁻¹ ∈ D.K

namespace Preserved
variable {D} (h : Preserved D)
include h

def act (g : G) : MulAut D.K where
  toFun x := ⟨_,h g x⟩
  invFun x := ⟨_,h g⁻¹ x⟩
  left_inv x := by apply Subtype.ext; dsimp; rw [map_inv]; group
  right_inv x := by apply Subtype.ext; dsimp; rw [map_inv]; group
  map_mul' x y := by
    apply Subtype.ext
    change embed g * (x.val * y.val) * (embed g)⁻¹ =
      embed g * x.val * (embed g)⁻¹ * (embed g * y.val * (embed g)⁻¹)
    group

lemma act_value (g : G) (x : D.K) :
    (h.act g x).val = embed g * x.val * (embed g)⁻¹ := rfl

lemma act_constant (g : G) : h.act g ∈ D.constants := by
  refine ⟨g, ?_⟩
  intro x
  obtain ⟨u,_,rfl⟩ := D.out x
  rfl

lemma act_mul (g g' : G) (x : D.K) : h.act (g*g') x = h.act g (h.act g' x) := by
  apply Subtype.ext
  rw [act_value,act_value,act_value,map_mul]
  group

end Preserved

/-- The analytic data for a common source box. L allows the extra
room for the small commutator factors used to separate lifts. -/
structure Box (D : Scale G) (X : Type) [MulAction G X] extends Layout G X where
  preserved : Preserved D
  L : Subgroup (Grid G)
  small : Subgroup (Grid G)
  includeSmall : small ≤ L
  support : ∀ x ∈ L, toLayout.Supported x
  cut : ∀ {x}, x ∈ L → ∀ m, mask m x ∈ L
  minor : ∀ {x}, x ∈ small → ∀ m, mask m x ∈ small
  extraction : ∀ {x}, x ∈ small → ∀ s k, pick s k x ∈ small
  col : ∀ {x}, x ∈ small → colUp x ∈ small
  up : ∀ {x}, x ∈ small → rowUp x ∈ small
  down : ∀ {x}, x ∈ small → rowDown x ∈ small
  factor : ∀ x ∈ small, ∃ w : Word L, SameEventually (val w).val x
  realize : ∀ x ∈ L, ∃ u : ℕ → G,
    tail u ∈ D.K ∧ ∀ ν, toLayout.Acts x ν (u ν)

namespace Box
variable {D} (B : Box D X)

def seq (x : B.L) := (B.realize x x.property).choose
lemma rapid (x : B.L) : tail (B.seq x) ∈ D.K := (B.realize x x.property).choose_spec.1
lemma chart (x : B.L) (ν : ℕ) : B.toLayout.Acts x ν (B.seq x ν) :=
  (B.realize x x.property).choose_spec.2 ν

variable [FaithfulSMul G X]
lemma seq_mul (x y : B.L) : B.seq (x*y) = B.seq x * B.seq y := by
  funext ν
  exact (B.chart (x*y) ν).unique
      ((B.chart x ν).mul (B.chart y ν) (B.support _ y.property)) (fun _ => rfl)

def pack : B.L →* D.K where
  toFun x := ⟨_,B.rapid x⟩
  map_mul' x y := by
    apply Subtype.ext
    change tail (B.seq (x*y)) = tail (B.seq x * B.seq y)
    rw [seq_mul]
  map_one' := by
    apply Subtype.ext
    have eq := B.seq_mul 1 1
    rw [one_mul] at eq
    have e : B.seq 1 = 1 :=
      mul_left_cancel (show B.seq 1 * B.seq 1 = B.seq 1 * 1 by rw [mul_one]; exact eq.symm)
    change tail (B.seq 1) = 1
    rw [e];rfl

def raw (x : Grid G) : D.K := by
  classical
  exact if hx : x ∈ B.L then B.pack ⟨x,hx⟩ else 1

lemma raw_value (x : Grid G) (h : x ∈ B.L) : B.raw x = B.pack ⟨x,h⟩ := by
  simp [raw,h]

lemma pack_germ (x y : B.L) (e : SameEventually x.val y.val) : B.pack x = B.pack y := by
  obtain ⟨N,h⟩ := e
  apply Subtype.ext
  change tail (B.seq x) = tail (B.seq y)
  apply tail_eq.mpr
  filter_upwards [eventually_ge_atTop N] with ν hν
  exact (B.chart x ν).unique (B.chart y ν) (fun i => h ν hν i.1 i.2)

def localData : LocalPacking B.small B.raw where
  L := B.L
  le := B.includeSmall
  Q := B.pack
  extendsP x h := (B.raw_value x (B.includeSmall h)).symm
  cut x := B.cut x.property
  germ := B.pack_germ
  words := B.factor

end Box
end FiniteOrderTools.Slots
