import TransportCore.PathsSquare
import TransportCore.AssemblyWidth

/-!
# A finite cubical chain complex with arbitrary coefficients

The axis order is fixed. A horizontal factor sits at an integer i,
a vertical factor goes from i to i+1. Every grid chain has finite
support, including in the unbounded orthant.
-/

noncomputable section
namespace FiniteOrderTools.Paths.Cube
open Finsupp Refinement
open scoped Classical

inductive Cell : ℕ → Type
  | unit : Cell 0
  | point {n} : ℕ → Cell n → Cell (n+1)
  | edge {n} : ℕ → Cell n → Cell (n+1)
  deriving DecidableEq

abbrev Grid (n : ℕ) (A : Type) [Zero A] := Cell n →₀ A

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] {n k : ℕ}

def H (i : ℕ) : Grid n A →+ Grid (n+1) A := liftAddHom fun c => singleAddHom (.point i c)
def V (i : ℕ) : Grid n A →+ Grid (n+1) A := liftAddHom fun c => singleAddHom (.edge i c)

lemma H_one (i : ℕ) (c : Cell n) (z : A) : H i (single c z) = single (.point i c) z :=
  liftAddHom_apply_single _ _ _
lemma V_one (i : ℕ) (c : Cell n) (z : A) : V i (single c z) = single (.edge i c) z :=
  liftAddHom_apply_single _ _ _

def Cell.dim : {n : ℕ} → Cell n → ℕ
  | 0,.unit => 0
  | _+1,.point _ c => c.dim
  | _+1,.edge _ c => c.dim + 1

@[simp] lemma dim_unit : Cell.unit.dim = 0 := rfl
@[simp] lemma dim_point (i : ℕ) (c : Cell n) : (Cell.point i c).dim = c.dim := rfl
@[simp] lemma dim_edge (i : ℕ) (c : Cell n) : (Cell.edge i c).dim = c.dim+1 := rfl

lemma Cell.dim_le (c : Cell n) : c.dim ≤ n := by
  induction c with
  | unit => exact le_rfl
  | point _ _ ih => exact ih.trans (Nat.le_succ _)
  | edge _ _ ih => exact Nat.succ_le_succ ih

def split (f g : ℕ → Grid n A →+ B) : Grid (n+1) A →+ B :=
  liftAddHom fun c => match c with
    | .point i t => (f i).comp (singleAddHom t)
    | .edge i t => (g i).comp (singleAddHom t)

lemma split_H (f g : ℕ → Grid n A →+ B) (i : ℕ) (u : Grid n A) :
    split f g (H i u) = f i u := by
  apply each_eq ((split f g).comp (H i)) (f i)
  intro c _
  rw [AddMonoidHom.comp_apply,H_one,split,liftAddHom_apply_single];rfl

lemma split_V (f g : ℕ → Grid n A →+ B) (i : ℕ) (u : Grid n A) :
    split f g (V i u) = g i u := by
  apply each_eq ((split f g).comp (V i)) (g i)
  intro c _
  rw [AddMonoidHom.comp_apply,V_one,split,liftAddHom_apply_single];rfl

lemma induction {P : ∀ {n}, Grid n A → Prop} (u : Grid n A)
    (zero : ∀ n, P (n:=n) 0)
    (add : ∀ {n} (x y : Grid n A), P x → P y → P (x+y))
    (base : ∀ z, P (single .unit z))
    (point : ∀ {n} (i : ℕ) (v : Grid n A), P v → P (H i v))
    (edge : ∀ {n} (i : ℕ) (v : Grid n A), P v → P (V i v)) : P u := by
  have b {n} (c : Cell n) (z : A) : P (single c z) := by
    induction c with
    | unit => exact base _
    | point i c ih => rw [← H_one]; exact point _ _ ih
    | edge i c ih => rw [← V_one]; exact edge _ _ ih
  induction u using Finsupp.induction with
  | zero => exact zero _
  | single_add i z u _ _ ih => exact add _ _ (b _ _) ih

def diff (d : A →+ A) : (n : ℕ) → Grid n A →+ Grid n A
  | 0 => liftAddHom fun _ => (singleAddHom .unit).comp d
  | n+1 => split (fun i => (H i).comp (diff d n))
    (fun i => H (i+1) - H i - (V i).comp (diff d n))

lemma diff_one (d : A →+ A) (z : A) :
    diff d 0 (single .unit z) = single .unit (d z) := by
  rw [diff,liftAddHom_apply_single];rfl

lemma diff_H (d : A →+ A) (i : ℕ) (u : Grid n A) :
    diff d (n+1) (H i u) = H i (diff d n u) := by rw [diff,split_H];rfl

lemma diff_V (d : A →+ A) (i : ℕ) (u : Grid n A) :
    diff d (n+1) (V i u) = H (i+1) u - H i u - V i (diff d n u) := by
  rw [diff,split_V];rfl

lemma diff_square (d : A →+ A) (e : ∀ a, d (d a) = 0) (u : Grid n A) :
    diff d n (diff d n u) = 0 := by
  induction u using Cube.induction with
  | zero => simp
  | add _ _ a b => simp only [map_add,a,b,zero_add]
  | base z => rw [diff_one,diff_one,e,single_zero]
  | point i v ih => rw [diff_H,diff_H,ih,map_zero]
  | edge i v ih =>
    rw [diff_V,map_sub,map_sub,diff_H,diff_H,diff_V,ih,map_zero,sub_zero,sub_self]

end FiniteOrderTools.Paths.Cube
