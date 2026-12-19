import KoszulLowering

/-! Finite reduction for a differential differing from the Koszul
differential by an operator of nonpositive polynomial order. -/

noncomputable section
namespace HaefligerThurston.Koszul
open TensorProduct MvPolynomial
variable {R L I W : Type} [CommRing R] [Algebra ℚ R] [AddCommGroup W] [Module R W]

lemma add_to_reachable (T : Module.End R W) (Z : Submodule R W)
    (hz : ∀ z ∈ Z, T z = 0) (m : ℕ) (hm : 0<m) (x : W)
    (h : T x - (m:R) • x ∈ reachable T Z hz) :
    x ∈ reachable T Z hz := by
  let c := algebraMap ℚ R (m:ℚ)⁻¹
  have e : c * (m:R) = 1 := by
    have hn : (m:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    unfold c
    rw [←map_natCast (algebraMap ℚ R),←map_mul,
      inv_mul_cancel₀ hn,map_one]
  apply descend_step T Z hz c
  have hp := (reachable T Z hz).smul_mem c ((reachable T Z hz).neg_mem h)
  rw [neg_sub,smul_sub,smul_smul,e,one_smul] at hp
  exact hp

omit [Algebra ℚ R] in
lemma corrections_are_boundaries (d H : Module.End R W) (sq : ∀ v, d (d v) = 0)
    (l : List R) (x : W) (hc : d x = 0) :
    ∃ y, steps (d*H+H*d) l x = x - d y := by
  induction l generalizing x with
  | nil => exact ⟨0,by rw [steps_nil,map_zero,sub_zero]⟩
  | cons a l ih =>
    have he : step (d*H+H*d) a x = x - d (a • H x) := by
      rw [step_apply,LinearMap.add_apply,Module.End.mul_apply,Module.End.mul_apply,
        hc,map_zero,add_zero,map_smul]
    obtain ⟨y,hy⟩ := ih (x-d (a • H x)) (by rw [map_sub,hc,sq,sub_zero])
    exact ⟨a • H x+y,by rw [steps_cons,he,hy,map_add,sub_sub]⟩

variable [AddCommGroup L] [Module R L] [DecidableEq I] [Fintype I] {C : Coordinates R L I}

namespace Perturbation
variable (P : Perturbation C W)

lemma degree_reduces (n : ℕ) : degreeLT R L I W n ≤ P.reducible := by
  induction n with
  | zero => rw [degree_zero];exact bot_le
  | succ n ih =>
    apply Submodule.span_le.mpr
    rintro x ⟨v,l,w,hl,rfl⟩
    change entry v (symbol R l) w ∈ P.reducible
    have h := C.normal_all v
    induction h using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨a,v,hv,rfl⟩ := h
      by_cases e : a.length+l.length = 0
      · have ea : a=[] := List.length_eq_zero_iff.mp (by omega)
        have eb : l=[] := List.length_eq_zero_iff.mp (by omega)
        subst a;subst l
        simpa [Coordinates.wedge,symbol] using P.zero_reducible hv w
      · exact add_to_reachable (R:=R) (W:=Complex R L I W) P.T (C.bottom W) P.bottom_zero _ (Nat.pos_of_ne_zero e) _
          (ih (degree_mono (Nat.le_of_lt_succ hl) (P.residual hv a l w)))
    | zero => simp [entry]
    | add x y _ _ h k => rw [entry_add_left]; exact P.reducible.add_mem h k
    | smul r x _ h => rw [entry_smul_left]; exact P.reducible.smul_mem _ h

theorem reduce (x : Complex R L I W) (hc : P.d x = 0) :
    ∃ y, x-P.d y ∈ C.bottom W := by
  obtain ⟨l,hl⟩ := exhaust P.reducible P.degree_reduces x
  obtain ⟨y,hy⟩ := corrections_are_boundaries (R:=R) (W:=Complex R L I W)
    P.d (C.H W) P.square l x hc
  exact ⟨y,hy ▸ hl⟩

end Perturbation
end HaefligerThurston.Koszul
