import FiniteDirect.SumBlocks
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Free word replacements on a variable family of blocks

The move data consist entirely of a free group equality, pointwise
identities in uncompressed arrays, and admissibility of the auxiliary
arrays. The corresponding equality inside the central extension is proved.
-/

open scoped Classical commutatorElement
namespace FiniteOrderTools.Summation
noncomputable section
variable {G E F H X : Type} [Group G] [Group E] [Group F] [Group H]

abbrev Pattern (X : Type) := ℕ → FreeGroup X × FreeGroup X
def product (p : Pattern X) (k : ℕ) := ⁅(p k).1,(p k).2⁆

/-- The argument equalities hold in the raw group. No coherent choice of
lifts for the actual table entries is required. -/
structure Matches (w : Table F) (s : Start) (d : ℕ) (p : Pattern X)
    (z : X → Row → F) : Prop where
  a : ∀ k < d, ∀ i, w.a i (s i+k) = FreeGroup.lift z (p k).1 i
  b : ∀ k < d, ∀ i, w.b i (s i+k) = FreeGroup.lift z (p k).2 i

def station (s : Start) : (Row → F) →* Grid F where
  toFun x i j := if j = s i then x i else 1
  map_one' := by funext i j; simp
  map_mul' x y := by
    funext i j
    by_cases h : j = s i <;> simp [h]

lemma pick_station {s : Start} {x : Grid F} {k : ℕ} {y : Row → F}
    (h : ∀ i, x i (s i+k) = y i) : pick s k x = station s y := by
  funext i j
  change (if j = s i then x i (s i+k) else 1) = (if j = s i then y i else 1)
  rw [h]

def atRow (i : Row) : (Row → F) →* F where
  toFun x := x i
  map_one' := rfl
  map_mul' _ _ := rfl

lemma Matches.raw {w : Table F} {s : Start} {d : ℕ} {p : Pattern X}
    {z : X → Row → F} (h : Matches w s d p z) (i : Row) :
    run (fun k => w.c i (s i+k)) d = atRow i (FreeGroup.lift z (run (product p) d)) := by
  rw [map_run, map_run]
  apply run_congr
  intro k hk
  rw [Table.c,comm_apply,h.a k hk i,h.b k hk i,product,map_commutatorElement,
    map_commutatorElement]
  rfl

namespace Packing
variable {C : Central E G} (B : Packing C F)
variable {w v : Table F} {s : Start} {d : ℕ} {p q : Pattern X} {z : X → Row → F}

/-- The auxiliary data may depend on both row indices. Each variable
is placed in the starting column before the word is evaluated. -/
def Ready (s : Start) (z : X → Row → F) : Prop :=
  ∀ x, station s (z x) ∈ B.D

def values (h : B.Ready s z) : X → B.D := fun x => ⟨_, h x⟩

def freeLift (h : B.Ready s z) : FreeGroup X →* E :=
  FreeGroup.lift (fun x => C.lift (B.hom (B.values h x)))

lemma p_freeLift (h : B.Ready s z) (t : FreeGroup X) :
    C.p (B.freeLift h t) = B.P (station s (FreeGroup.lift z t)) := by
  have e : C.p.comp (B.freeLift h) = B.hom.comp (FreeGroup.lift (B.values h)) := by
    apply FreeGroup.ext_hom
    intro x
    simp [freeLift]
  have f : B.D.subtype.comp (FreeGroup.lift (B.values h)) =
      (station s).comp (FreeGroup.lift z) := by
    apply FreeGroup.ext_hom
    intro x
    simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
    rfl
  exact (DFunLike.congr_fun e t).trans (congrArg B.P (DFunLike.congr_fun f t))

theorem match_run (hz : B.Ready s z) (hm : Matches w s d p z) :
    run (B.cc w s) d = B.freeLift hz (run (product p) d) := by
  rw [map_run]
  apply run_congr
  intro k hk
  rw [product,map_commutatorElement,cc,pick_station (hm.a k hk),pick_station (hm.b k hk)]
  exact C.bracket_eq (B.p_freeLift hz _) (B.p_freeLift hz _)

/-- The sole algebraic law in a move is a bounded identity in a free
group. Blanks at the end allow different lengths on the two sides. -/
structure Move (w v : Table F) where
  Alphabet : Type
  s : Start
  d : ℕ
  before : Pattern Alphabet
  after : Pattern Alphabet
  z : Alphabet → Row → F
  ready : B.Ready s z
  old : Matches w s d before z
  new : Matches v s d after z
  law : run (product before) d = run (product after) d
  outsideA : SameOff (Band s d) w.a v.a
  outsideB : SameOff (Band s d) w.b v.b

namespace Move
variable {B} (M : B.Move w v)

/-- Equality after packing and lifting follows from the *same* free
identity applied once, regardless of the number of active slots. -/
lemma up_eq : run (B.cc w M.s) M.d = run (B.cc v M.s) M.d := by
  rw [B.match_run M.ready M.old, B.match_run M.ready M.new,M.law]

lemma outsideU : SameOff (Band M.s M.d) w.u v.u := by
  intro i j hj
  apply run_equal_outside (s := M.s i) (d := M.d)
    (fun k => Table.SameOff_c M.outsideA M.outsideB i k) _ j hj
  rw [M.old.raw i,M.new.raw i,M.law]

include M in
theorem preserves (hw : B.Good w) (hv : B.Good v) : B.Z w = B.Z v :=
  B.Z_replace hw hv M.outsideA M.outsideB M.outsideU M.up_eq

end Move
end Packing
end
end FiniteOrderTools.Summation
