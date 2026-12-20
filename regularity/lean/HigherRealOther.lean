import HigherRealPositive

/-! The non-anchor coefficient cells on all positive currents and the
commuting matrix units acting on the anchor direction. -/

noncomputable section
namespace HaefligerThurston.Pinned
open Module MvPolynomial
variable {A R J : Type} [CommRing A] [Fintype R] [DecidableEq R] (τ : Option J → Aˣ)

namespace Ops

def ordinary (c : J) : Cell R (0:A) (Coeff R J A) where
  L := L τ (some c)
  U := leftD c
  B := marker (some c)
  UU := leftDD c c
  BU i j a := marker_leftD _ _ _ _ _
  BL := (cell τ (some c)).BL
  BB := marker_bracket _
  TL f p := by
    simp only [Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib,transport,map_sum,map_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_assoc,UL,mul_add,←mul_assoc,←mul_assoc,
      ←map_mul (L τ _) p,mul_comm p,map_mul,add_sub_cancel_right]

lemma central_ordinary {W : Ops R J A} {c : J} (h : Central (some c) W)
    (f : Positive R A) : Commute W ((ordinary τ c).rho f) := by
  rw [Cell.rho_apply]
  apply Commute.sub_right
  · apply Commute.sum_right
    exact fun a _ => (commute_L τ h.1 _).mul_right (h.2.1 a)
  · apply Commute.sum_right
    intro a _
    apply Commute.sum_right
    exact fun b _ => (commute_L τ h.1 _).mul_right (h.2.2 a b)

lemma ordinary_commute {c d : J} (h : c ≠ d) (f g : Positive R A) :
    Commute ((ordinary τ c).rho f) ((ordinary τ d).rho g) := by
  have e : some c ≠ some d := fun h' => h (Option.some.inj h')
  apply central_ordinary
  exact ⟨fun a => (central_ordinary τ (Y_central e a) f).symm,
    fun a => (central_ordinary τ (U_central e a) f).symm,
    fun a b => (central_ordinary τ (marker_central e a b) f).symm⟩

variable [Fintype J]

def others : Positive R A →ₗ[A] Ops R J A := ∑ c : J, (ordinary τ c).rho

lemma others_lie (f g : Positive R A) :
    others τ ⁅f,g⁆ = others τ f * others τ g - others τ g * others τ f := by
  simp only [others,LinearMap.sum_apply]
  rw [Finset.sum_mul,Finset.mul_sum (a:=∑ c, (ordinary τ c).rho g),←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib,Finset.sum_eq_single c,Cell.rho_lie]
  · intro d _ hd
    exact sub_eq_zero.mpr (ordinary_commute τ hd.symm _ _).eq
  · simp

lemma others_pinned (f : K R (τ none : A)) :
    rho τ f = (cell τ none).rho f + others τ (Positive.ofPinned (τ none) f) := by
  rw [rho,LinearMap.sum_apply,Fintype.sum_option,others,LinearMap.sum_apply]
  rfl

lemma central_others {W : Ops R J A} (h : ∀ c : J, Central (some c) W)
    (f : Positive R A) : Commute W (others τ f) := by
  rw [others,LinearMap.sum_apply]
  exact Commute.sum_right _ _ _ fun c _ => central_ordinary τ (h c) f

end Ops

namespace Marked

def E (a b : R) : End A (Marked R τ) :=
  restrict τ (Op.unit (m none a) (m none b)) (fun c => euler_unit c none a b)

lemma E_apply (a b : R) (v : Marked R τ) :
    (E τ a b v).val = Op.unit (m none a) (m none b) v.val := rfl

lemma E_bracket (a b c d : R) :
    E τ a b * E τ c d - E τ c d * E τ a b =
      (if b=c then E τ a d else 0) - (if d=a then E τ c b else 0) := by
  classical
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  have h := LinearMap.congr_fun (Op.unit_bracket (m (J:=J) none a) (m none b)
      (m none c) (m none d)) v.val
  simp only [m,Prod.mk.injEq,true_and] at h
  split_ifs at h ⊢ <;> exact h

variable [Fintype J]

lemma euler_others (f : Positive R A) (c : Option J) : Commute (euler c) (Ops.others τ f) :=
  Ops.central_others τ (fun d => euler_central c (some d)) f

def other : Positive R A →ₗ[A] End A (Marked R τ) where
  toFun f := restrict τ (Ops.others τ f) (euler_others τ f)
  map_add' f g := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact LinearMap.congr_fun (map_add (Ops.others τ) f g) v.val
  map_smul' r f := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact LinearMap.congr_fun (map_smul (Ops.others τ) r f) v.val

lemma other_apply (f : Positive R A) (v : Marked R τ) :
    (other τ f v).val = Ops.others τ f v.val := rfl

lemma other_lie (f g : Positive R A) :
    other τ ⁅f,g⁆ = other τ f * other τ g - other τ g * other τ f :=
  LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun (Ops.others_lie τ f g) v.val)

lemma E_other (a b : R) (f : Positive R A) : Commute (E τ a b) (other τ f) := by
  have h : Commute (Ops.marker none a b) (Ops.others τ f) :=
    Ops.central_others τ (fun c => Ops.marker_central (Option.some_ne_none c) a b) f
  have e : Commute (Op.unit (m (J:=J) none a) (m none b)) (Ops.others τ f) := by
    unfold Ops.marker at h
    split at h
    · simpa only [Commute,SemiconjBy,add_mul,mul_add,one_mul,mul_one,
        add_left_inj] using h
    · simpa only [add_zero] using h
  exact LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun e.eq v.val)

end Marked
end HaefligerThurston.Pinned
