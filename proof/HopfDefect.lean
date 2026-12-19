import HopfPatch

/-!
# One exact free replacement for an evaluated defect

A plan remembers only the finite free identity. The three evaluations
are independent of the common evaluation of the final alphabet. Every
difference between corresponding letters is retained.
-/

noncomputable section
namespace HaefligerThurston.Hopf.Rewrite
open Summation
variable {G H X Y : Type} [Group G] [Group H]

structure Plan (X Y : Type) where
  u : Word X
  v : Word (FreeGroup Y)
  l : X → Y
  r : X → Y
  m : X → Y
  eqn : substituted l r m u = val v

lemma eval_val (a : X → G) (s : Word X) :
    val (onWord a s) = FreeGroup.lift a (freeVal s) := by
  rw [freeVal,← val_map,on_comp]
  congr 2
  exact funext (fun x => FreeGroup.lift_apply_of.symm)

lemma eval_map (a : Y → G) (f : X → Y) (w : FreeGroup X) :
    FreeGroup.lift a (FreeGroup.map f w) = FreeGroup.lift (a ∘ f) w := by
  have e : (FreeGroup.lift a).comp (FreeGroup.map f) = FreeGroup.lift (a ∘ f) := by
    apply FreeGroup.ext_hom
    intro x
    simp
  exact DFunLike.congr_fun e w

namespace Plan
variable (P : Plan X Y) (a b c : X → G) (d : Y → G)

def S (a : X → G) := onWord a P.u
def Sdefect (a b c : X → G) := P.S a ++ P.S b ++ rev (P.S c)

def compare (a b : X → G) : Cells G := onWord (fun x => (a x,b x)) P.u

def cells (a b c : X → G) (d : Y → G) : Cells G :=
  P.compare (d ∘ P.l) a ++ P.compare (d ∘ P.r) b ++ rev (P.compare (d ∘ P.m) c)

def D (a b c : X → G) (d : Y → G) : Word G :=
  strip (P.cells a b c d) ++ onWord (FreeGroup.lift d) P.v

def cost := 6 * P.u.length + P.v.length

omit [Group G] in
@[simp] lemma length_S : (P.S a).length = P.u.length := on_length _ _

@[simp] lemma length_D : (P.D a b c d).length = P.cost := by
  simp only [D, List.length_append,strip_length,cells,rev_length,compare,on_length,cost]
  omega

omit [Group G] in
lemma left_S : onWord Prod.fst (P.compare a b) = P.S a := by
  rw [compare,on_comp];rfl

omit [Group G] in
lemma right_S : onWord Prod.snd (P.compare a b) = P.S b := by
  rw [compare,on_comp];rfl

lemma common :
    val (onWord Prod.fst (P.cells a b c d)) = val (onWord (FreeGroup.lift d) P.v) := by
  rw [cells,on_append,on_append,on_rev,P.left_S,P.left_S,P.left_S,val_append,val_append,
    val_rev,val_map,← P.eqn,substituted,map_mul,map_mul,map_inv]
  simp only [S,eval_val,eval_map]

omit [Group G] in
lemma actual : onWord Prod.snd (P.cells a b c d) = P.Sdefect a b c := by
  rw [cells,on_append,on_append,on_rev,P.right_S,P.right_S,P.right_S,Sdefect]

theorem exact_defect :
    val (P.D a b c d) = val (P.S a) * val (P.S b) * (val (P.S c))⁻¹ := by
  rw [D,val_append,← P.common a b c d, strip_val,P.actual,Sdefect,val_append,val_append,val_rev]

variable {a b c d} {T : G → Prop}

structure Call (T : G → Prop) (a b c : X → G) (d : Y → G) : Prop where
  left : ∀ x, T ((d (P.l x))⁻¹ * a x)
  right : ∀ x, T ((d (P.r x))⁻¹ * b x)
  merge : ∀ x, T ((d (P.m x))⁻¹ * c x)
  rel : ∀ e ∈ P.v, T (FreeGroup.lift d e.2)

lemma compare_matches (h : ∀ x, T ((a x)⁻¹*b x)) : Matches T (P.compare a b) := by
  intro p hp
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
  exact ⟨h _,h _⟩

theorem mixed_D (h : P.Call T a b c d) : Mixed T (P.D a b c d) := by
  apply Mixed.append
  · apply strip_mixed
    exact ((P.compare_matches (a:=d ∘ P.l) h.left).append
      (P.compare_matches (a:=d ∘ P.r) h.right)).append
      (P.compare_matches (a:=d ∘ P.m) h.merge).inverse
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact Or.inr (Tagged.plain (h.rel _ hq))

end Plan
end HaefligerThurston.Hopf.Rewrite
