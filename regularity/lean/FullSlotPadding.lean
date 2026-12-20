import FullSlotColorPairs

/-!
# A common number of positive and negative palette entries in every slot
-/

noncomputable section
namespace HaefligerThurston.Fourier.Vertical.Stage
open Filter Real Smooth AffinePlot AffinePlot.Sheets
open scoped Classical Topology ContDiff RealInnerProductSpace
open ThinArray ThinArray.Slit Slot Slot.Boxes Assembly
open Graph Graph.Color
open FiniteSlot.Occurrences
open Refinement.Tuples FreeAbelianGroup

variable {ι I : Type} [Fintype ι] {n m b N : ℕ}
  {X : Stage ι I} {K : Slot.Chart ι N b}
  {d : ℝ} {A : ℕ → ℝ} {L : List ι} {z : Sheets.Bundle ι}

def idle (ι : Type) [Fintype ι] (n : ℕ) : Sheets.Paint ι n :=
  Diagram.Family.point _ _ 1

lemma idle_mem (hd : 0 ≤ d) (ha : ∀ r, 0 ≤ A r) (K : Slot.Chart ι N b) (n : ℕ) :
    K.Mem d A (idle ι n) := by
  constructor
  · intro i
    refine ⟨fun _ => 1,?_,fun _ => 0,contDiff_const,?_,?_⟩
    · intro t
      change _ = (1 : Actual ι) * (1 : Actual ι)⁻¹
      rw [map_one,inv_one,one_mul]
    · intro r z j hj
      have nn := mul_nonneg hd (ha r)
      cases j with
      | zero => rw [norm_iteratedFDeriv_zero,norm_zero];exact nn
      | succ j => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _),Pi.zero_apply,norm_zero];exact nn
    intro t x
    exact (sub_self x).symm
  exact fun _ _ => Graph.Same.refl _ _

def admissible (K : Slot.Chart ι N b) (d : ℝ) (A : ℕ → ℝ) (n : ℕ)
    (v : FreeAbelianGroup (Color.Source ι (Set ι))) :=
  ∃ p : Sheets.Paint ι n, K.Mem d A p ∧ v = of (represented n p)

lemma padded_list (hd : 0 ≤ d) (ha : ∀ r, 0 ≤ A r)
    (h : Terms (admissible K d A n) m (Source.unpack ι _ z))
    (g : z ∈ Diagram.Grid.genuine (base ι (Set ι))) (l : Sheets.forget ι z = 0) :
    ∃ p q : Fin m → Sheets.Paint ι n, (∀ k, K.Mem d A (p k)) ∧
      (∀ k, K.Mem d A (q k)) ∧ pair (represented n) p q = Source.unpack ι _ z := by
  let S := {p : Sheets.Paint ι n // K.Mem d A p}
  let f := fun x : S => represented n x.val
  have e : Terms (fun a => ∃ x, a = of (f x)) m (Source.unpack ι _ z) := by
    apply h.relax
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  obtain ⟨p,q,hpq⟩ := FiniteSlot.Occurrences.signed f ⟨_,idle_mem hd ha K n⟩ e
    _ (Source.keep_zero g (Sheets.outside ι) l)
  exact ⟨fun k => (p k).val,fun k => (q k).val,fun k => (p k).property,
    fun k => (q k).property,hpq⟩

end HaefligerThurston.Fourier.Vertical.Stage
