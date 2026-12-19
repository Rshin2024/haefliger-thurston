import DevelopmentEncode

/-! Recover one based label from its unbased family. For a family
with no valid representative the map is assigned the basepoint. -/
noncomputable section
namespace HaefligerThurston.Development
open Smooth Fourier AffinePlot AffinePlot.Sheets
open Refinement Refinement.Tuples Diagram
open scoped Classical Diagram
variable {ι X Y I : Type} [Fintype ι] {n m r : ℕ}

namespace Finite
open Diagram.Bary
open Placement.Linear.Model (gen red)

def based (F : Family (principal ι) (Fin (n+1))) (t : Point n) :=
  F.value (ofWeights id t) * (F.vertex (Fin.last n))⁻¹

def decode (F : Family (principal ι) (Fin (n+1))) : Plot ι n :=
  if h : ∃ x : Plot ι n, x.val = based F then h.choose else FiniteSlot.Plot.base

lemma decode_form (x : Plot ι n) : decode (form x.val) = x := by
  have e : x.val = based (form x.val) := by
    funext t
    change x.val t = x.val (Graph.coordinates (ofWeights id t)) * (x.val (last n))⁻¹
    rw [coord,x.based,inv_one,mul_one]
  have h : ∃ y : Plot ι n, y.val = based (form x.val) := ⟨x,e⟩
  rw [decode,dite_eq_left h]
  exact FiniteSlot.Plot.ext (congrFun (h.choose_spec.trans e.symm))

lemma decode_move (F : Family (principal ι) (Fin (n+1))) (u : Equiv.Perm (Space ι)) :
    decode (F.move u) = decode F := by
  have h : based (F.move u) = based F := by
    funext t
    change F.value _ * u * (F.vertex _ * u)⁻¹ = _
    rw [mul_inv_rev,←mul_assoc,mul_inv_cancel_right]
    rfl
  unfold decode
  simp only [h]

lemma decode_pull (x : Plot ι n) (v : Fin (m+1) → Fin (n+1)) :
    decode ((form x.val).pull v) = x.pull (corner ∘ v) := by
  have e := decode_form (x.pull (corner ∘ v))
  rwa [pull,decode_move] at e

def atom : Diagram.Cell (principal ι) → (space ι).A
  | ⟨0,_⟩ => 0
  | ⟨_+1,F⟩ => gen (M:=space ι) (decode F)

lemma atom_move (F : Family (principal ι) (Fin n)) (u : Equiv.Perm (Space ι)) :
    atom ⟨n,F.move u⟩ = atom ⟨n,F⟩ := by
  cases n with
  | zero => rfl
  | succ => rw [atom,atom,decode_move]

end Finite
end HaefligerThurston.Development
