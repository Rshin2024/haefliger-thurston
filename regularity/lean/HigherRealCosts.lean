import HigherRealBridge

/-!
# Uniform Laurent estimates on specialized normal symbols

The filtration tracks the lower edge r and the additional margin w of
one distinguished slot. The scale b may vary across specializations.
Only coordinate and derivative invariance and the single Laurent shifts
are inputs.
-/

noncomputable section
namespace HaefligerThurston.Pinned.Universal

open Module MvPolynomial Pack
variable {Y : Type} [AddCommGroup Y] [Module ℚ Y]

structure Levels (Y : Type) [AddCommGroup Y] [Module ℚ Y] where
  atLevel : ℤ → ℤ → ℤ → Submodule ℚ Y
  lower : ∀ b r t w, t ≤ r → atLevel b r w ≤ atLevel b t w

namespace Levels
variable (D : Levels Y)

def Bound (u : ℤ → End ℚ Y) (d : ℤ) : Prop :=
  ∀ b, 1 ≤ b → ∀ r w, 0 ≤ w → ∀ v ∈ D.atLevel b r w, u b v ∈ D.atLevel b (r-d*b) w

def Finite (u : ℤ → End ℚ Y) : Prop := ∃ d : ℤ, 0 ≤ d ∧ D.Bound u d

variable {D}

lemma Bound.weaken {u : ℤ → End ℚ Y} {c d : ℤ} (h : D.Bound u c) (hc : c ≤ d) :
    D.Bound u d := by
  intro b hb r w hw v hv
  exact D.lower b _ _ _ (sub_le_sub_left
    (mul_le_mul_of_nonneg_right hc (by omega : 0 ≤ b)) _) (h b hb r w hw v hv)

lemma Finite.add {f g : ℤ → End ℚ Y} (hf : D.Finite f) (hg : D.Finite g) :
    D.Finite (fun b => f b + g b) := by
  obtain ⟨c,hc,h⟩ := hf
  obtain ⟨d,hd,k⟩ := hg
  refine ⟨max c d,by omega,?_⟩
  intro b hb r w hw v hv
  exact Submodule.add_mem _ (h.weaken (le_max_left _ d) b hb r w hw v hv)
    (k.weaken (le_max_right c _) b hb r w hw v hv)

lemma Finite.mul {f g : ℤ → End ℚ Y} (hf : D.Finite f) (hg : D.Finite g) :
    D.Finite (fun b => f b * g b) := by
  obtain ⟨c,hc,h⟩ := hf
  obtain ⟨d,hd,k⟩ := hg
  refine ⟨d+c,by omega,?_⟩
  intro b hb r w hw v hv
  rw [add_mul,←sub_sub]
  exact h b hb _ w hw _ (k b hb r w hw v hv)

lemma finite_many {I : Type} (s : Finset I) (f : I → ℤ → End ℚ Y)
    (hf : ∀ i ∈ s, D.Finite (f i)) :
    ∃ c : ℤ, 0 ≤ c ∧ ∀ i ∈ s, D.Bound (f i) c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,by simp⟩
  | @insert a s h ih =>
    obtain ⟨d,hd,l⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨c,hc,k⟩ := hf a (Finset.mem_insert_self ..)
    refine ⟨max d c,by omega,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|h
    · exact k.weaken (le_max_right _ _)
    · exact (l i h).weaken (le_max_left _ _)

end Levels

variable {R J : Type} [Fintype J] [DecidableEq J] [DecidableEq R]
  (D : Levels Y) (W : ℤ → System R J Y)

structure Controlled : Prop where
  X : ∀ i, D.Bound (fun b => (W b).X i) 0
  derivative : ∀ i, D.Bound (fun b => (W b).D i) 0
  pos : ∀ c, D.Bound (fun b => ((W b).T c : End ℚ Y)) 1
  neg : ∀ c, D.Bound (fun b => (↑((W b).T c)⁻¹ : End ℚ Y)) 1

namespace Controlled
variable {D W} (h : Controlled D W)
include h

lemma coeff (z : Base R J) : D.Finite (fun b => (W b).coeff z) := by
  induction z using generate with
  | hq r =>
    refine ⟨0,le_rfl,?_⟩
    intro b hb a w hw v hv
    dsimp only
    rw [AlgHom.commutes,Module.algebraMap_end_apply,zero_mul,sub_zero]
    exact Submodule.smul_mem _ _ hv
  | ha p q l m => simp only [map_add];exact l.add m
  | hm p q l m => simp only [map_mul];exact l.mul m
  | hx i => simp only [System.coeff_position];exact ⟨0,le_rfl,h.X _⟩
  | ht c => simp only [System.coeff_time];exact ⟨1,by decide,h.pos _⟩
  | hi c => simp only [System.coeff_inverse];exact ⟨1,by decide,h.neg _⟩

lemma symbol (z : Symbol R J) : D.Finite (fun b => Ordered.act (W b).cell z) := by
  induction z using MvPolynomial.induction_on with
  | C c => simp only [Ordered.act_C];exact h.coeff c
  | add p q l m => simp only [map_add];exact l.add m
  | mul_X p i hp =>
    rw [mul_comm]
    simp only [Ordered.act_X]
    exact Levels.Finite.mul (f:=fun b => (W b).D i) ⟨0,le_rfl,h.derivative _⟩ hp

variable [Fintype R]

lemma evaluate (v : Coefficients R J) :
    ∃ d : ℤ, 0 ≤ d ∧ ∀ b : ℤ, 1 ≤ b → ∀ r w, 0 ≤ w →
      ∀ y ∈ D.atLevel b r w, ∀ κ,
        (W b).unpack ((W b).evalMap y v) κ ∈ D.atLevel b (r-d*b) w := by
  obtain ⟨d,hd,k⟩ := Levels.finite_many (D:=D) Finset.univ
    (fun κ b => Ordered.act (W b).cell (get κ v))
    (fun κ _ => h.symbol (get κ v))
  exact ⟨d,hd,fun b hb r w hw y hy κ => k κ (Finset.mem_univ _) b hb r w hw y hy⟩

end Controlled
end HaefligerThurston.Pinned.Universal
