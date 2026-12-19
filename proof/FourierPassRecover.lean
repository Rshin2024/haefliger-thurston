import FourierPassAPI
import FourierRoundBuild
/-!
# Regaining any finite spatial order from a fixed margin of three time powers
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Pass
open Smooth Prefix Prefix.Phase Prefix.Torus AffinePlot.Sheets Real Filter
open scoped ContDiff Topology

variable {ι : Type} [Fintype ι] {q p n i j k l s m P Q L d r r₀ : ℕ}
  {b : Phase.Frame ι} {T t H A B C ε δ : ℝ} {g h x y : Lifts ι}
  {f : Torus.Field ι} {M K : ℕ→ℝ}

def order (k P : ℕ) := (k+1)*(P+3)

lemma order_ge (k P : ℕ) : k+1 ≤ order k P :=
  Nat.le_mul_of_pos_right _ (by omega)

def fee (k P : ℕ) (C : ℝ) := (2*8^order k P)^k * (3+C)

lemma scale_root (ht : 0<t) (hu : t≤1) (k : ℕ) :
    ∃ z : ℝ, 0<z ∧ z≤1 ∧ z^(k+1)=t :=
  ⟨t^(((k+1:ℕ):ℝ)⁻¹),by positivity,rpow_le_one ht.le hu (by positivity),
    rpow_inv_natCast_pow ht.le (by omega)⟩

theorem recover (ht : 0<t) (hu : t≤1) (e : t*fee k P C ≤ 1) (hf : Regular f)
    (a : Small (3*t^(P+2)) f) (b : Rapid.Size f (order k P) (C*t⁻¹)) :
    Rapid.Size f k (t^P) := by
  obtain ⟨z,hz,hu',he⟩ := scale_root ht hu k
  have hC := nonneg_of_mul_nonneg_left b.nonneg (inv_pos.mpr ht)
  have hn := order_ge k P
  have hb := Tame.bounded_periodic hf.smooth hf.per
  have h₀ : Rapid.jet f 0 ≤ 3*t^(P+2) := by
    apply Rapid.Size.jet_le
    intro x i hi
    rw [show i=0 by omega,norm_iteratedFDeriv_zero]
    exact a x
  have hv : Rapid.jet f (order k P)*z^(order k P) ≤ C*t^(P+2) := by
    apply (mul_le_mul_of_nonneg_right b.jet_le (pow_nonneg hz.le _)).trans
    rw [order,pow_mul,he,pow_succ' t (P+2),mul_assoc,inv_mul_cancel_left₀ ht.ne']
  intro x i hi
  have h := Rapid.interpolate hb hf.smooth (show i≤order k P by omega) hz
  have hw : t ≤ z^i := he.symm.le.trans (pow_le_pow_of_le_one hz.le hu' (by omega))
  apply le_of_mul_le_mul_right _ ht
  apply (mul_le_mul (hb.le i x) hw ht.le (hb.nn _)).trans
  apply h.trans
  have hp : (1:ℝ) ≤ 2*8^order k P :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  apply (mul_le_mul (pow_le_pow_right₀ hp hi) (add_le_add h₀ hv)
    (add_nonneg (hb.nn _) (mul_nonneg (hb.nn _) (by positivity))) (by positivity)).trans
  have u := mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ t^P*t)
  unfold fee at u
  rw [pow_add]
  linarith

lemma difference {f g : Lifts ι} (a : Near (3*t^(P+2)) (action f) (action g))
    (ht : 0<t) (hu : t≤1) (e : t*fee k P (2*C) ≤ 1)
    (b : torusGauge f (order k P) ≤ C*t⁻¹)
    (c : torusGauge g (order k P) ≤ C*t⁻¹) :
    Rapid.Size (action f-action g) k (t^P) := by
  have h : action f-action g =
      AffinePlot.Sheets.displacement f-AffinePlot.Sheets.displacement g := by
    rw [AffinePlot.Sheets.displacement,AffinePlot.Sheets.displacement,sub_sub_sub_cancel_right]
  have hb := a.small
  rw [h] at hb ⊢
  exact recover ht hu e (Upgrade.sub_regular (regular f) (regular g)) hb
    ((Upgrade.sub_size (regular f) (regular g)
      ((Tame.size f _).mono le_rfl b) ((Tame.size g _).mono le_rfl c)).mono
        le_rfl (le_of_eq (by ring)))

end HaefligerThurston.Fourier.Tower.Pass
