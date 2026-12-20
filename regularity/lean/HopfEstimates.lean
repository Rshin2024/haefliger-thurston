import HopfRemove

/-!
# Quantitative assumptions on individual factors

The declarations keep the small argument separate from the fixed
product bound. Only the small argument needs a factorization.
-/

noncomputable section
namespace HaefligerThurston.Hopf.Rewrite
open Summation
variable {G : Type} [Group G] {J K : ℕ} {A Next base tiny small factor : G → Prop}

def Mark (base small : G → Prop) (K : ℕ) (e : G × G) :=
  Bounded base K e.1 ∧ Bounded base K e.2 ∧ (small e.1 ∨ small e.2)

/-- A controls all auxiliary variables. A factor and its conjugate
must meet the next-stage bound. -/
structure Estimates (J K : ℕ) (A Next base tiny small factor : G → Prop) : Prop where
  one : base 1
  aux : ∀ x, Bounded base K x → A x
  action : ∀ c e, Bounded base K c → tiny e → small (c*e*c⁻¹)
  factor_one : factor 1
  factor_aux : ∀ x, factor x → A x
  fresh : ∀ x, factor x → Next x
  conj : ∀ u x, Bounded base K u → factor x → Next (u*x*u⁻¹)
  decompose : ∀ v, small v → ∃ w : Word G, w.length ≤ J ∧ val w = v ∧ RowIn factor w

namespace Estimates
variable (h : Estimates J K A Next base tiny small factor)
include h

lemma legal (hK : 1 ≤ K) (x : G) (hx : base x) : A x := h.aux _ ((Bounded.var hx).mono hK)

theorem remove {e : G × G} (he : Mark base small K e) :
    ∃ l : Word G, l.length = 2*J ∧ RowIn Next l ∧
      (Uses (Eliminate.right J) A [e] l ∨ Uses (Eliminate.left J) A [e] l) := by
  have ho {u : G} (hu : Bounded base K u) {w : Word G} (hw : RowIn factor w) :
      RowIn Next (Eliminate.output J u w) :=
    ((pad_inside hw h.factor_one J).conj (fun x => h.conj u x hu)).append
      ((pad_inside hw h.factor_one J).weaken h.fresh).rev
  obtain ⟨a,b⟩ := e
  obtain ⟨ha,hb,hm⟩ := he
  rcases hm with sm|sm
  · obtain ⟨w,hw,e,hf⟩ := h.decompose a sm
    refine ⟨rev (Eliminate.output J b w),by rw [rev_length,Eliminate.length_output],
      (ho hb hf).rev, Or.inr ?_⟩
    rw [← e]
    exact Eliminate.use_left (h.aux _ hb) (hf.weaken h.factor_aux) (h.factor_aux _ h.factor_one) hw
  · obtain ⟨w,hw,e,hf⟩ := h.decompose b sm
    refine ⟨Eliminate.output J a w,Eliminate.length_output _ _,ho ha hf, Or.inl ?_⟩
    rw [← e]
    exact Eliminate.use_right (h.aux _ ha) (hf.weaken h.factor_aux) (h.factor_aux _ h.factor_one) hw

end Estimates
end HaefligerThurston.Hopf.Rewrite
