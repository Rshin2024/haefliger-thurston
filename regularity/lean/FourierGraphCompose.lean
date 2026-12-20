import FourierGraphEval
import FourierGaugeResult
import GridMesh
/-!
# Controlled destination-dependent simplex substitutions
-/
noncomputable section
namespace HaefligerThurston.Fourier.Graph
open Smooth AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff

variable {ι : Type} [Fintype ι]

open AffinePlot Rapid
variable {X Y : Type} {n m k j r : ℕ} {d c ε : ℝ} {A B C : ℕ→ℝ}
  {p : Point n→Actual ι} {g : Point n→Lifts ι}
  {γ : Point m→Ω ι→Point n}

abbrev ambient (m : ℕ) (ι : Type) [Fintype ι] := Param m × Space ι

def selector (P : ambient m ι → Param n) (z : ambient m ι) := (P z,z.2)

lemma selector_smooth {P : ambient m ι → Param n} (h : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (selector P) := h.prodMk contDiff_snd

lemma second_size (m : ℕ) (x : ambient m ι) (hj : 1≤j) :
    ‖iteratedFDeriv ℝ j (Prod.snd : ambient m ι → Space ι) x‖ ≤ 1 := by
  let L := ContinuousLinearMap.snd ℝ (Param m) (Space ι)
  change ‖iteratedFDeriv ℝ j (L ∘ id) x‖ ≤ _
  exact (L.norm_iteratedFDeriv_comp_left (show ContDiffAt ℝ ∞ id x from contDiffAt_id) (by simp)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..)).trans
      (id_bound j hj x))

lemma selector_bound {P : ambient m ι → Param n} (h : ContDiff ℝ ∞ P) (a : Size P r c)
    (x : ambient m ι) (hj : 1≤j) (e : j≤r) :
    ‖iteratedFDeriv ℝ j (selector P) x‖ ≤ (c+1)^j := by
  let L := ContinuousLinearMap.inl ℝ (Param n) (Space ι)
  let M := ContinuousLinearMap.inr ℝ (Param n) (Space ι)
  let σ := (Prod.snd : ambient m ι → Space ι)
  have eq : selector P = L ∘ P + M ∘ σ := by
    funext z
    change (P z,z.2) = (P z,(0:Space ι)) + ((0:Param n),z.2)
    simp
  have hm : ContDiff ℝ ∞ σ := contDiff_snd
  rw [eq,iteratedFDeriv_add ((L.contDiff.comp h).of_le (by simp))
    ((M.contDiff.comp hm).of_le (by simp)), Pi.add_apply]
  apply (norm_add_le _ _).trans
  apply le_trans _ (le_self_pow₀ (le_add_of_nonneg_left (a x).nonneg) (by omega : j≠0))
  refine add_le_add ((Gauge.post (L:=L) (ContinuousLinearMap.norm_inl_le_one ..) h a) x j e) ?_
  exact (M.norm_iteratedFDeriv_comp_left hm.contDiffAt (by simp)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ..)).trans
      (second_size _ x hj))

def cost (A B : ℕ→ℝ) (r : ℕ) := Gauge.price r (A r) (B r+1)

lemma cost_nn (ha : ∀ r, 0≤A r) (hb : ∀ r, 0≤B r) (r : ℕ) :
    0 ≤ cost A B r := Gauge.price_nn (ha r) (add_nonneg (hb r) zero_le_one) _

def Parametric (B : ℕ→ℝ) (γ : Point m → Ω ι → Point n) :=
  Gauge.Extension 1 B (fun t x => (γ t (project x)).val)

lemma substitute {v : Point n → Space ι → Space ι} (hv : Gauge.Extension d A v)
    (h : Parametric B γ) :
    Gauge.Extension d (cost A B) (fun t x => v (γ t (project x)) x) := by
  obtain ⟨P,hP,bP,eqP⟩ := h
  obtain ⟨U,hU,bU,eqU⟩ := hv
  refine ⟨U ∘ selector P,hU.comp (selector_smooth hP),?_,?_⟩
  · intro r x j hj
    have e : Size P r (B r) := by simpa using bP r
    have hh := (e x).nonneg
    have hd := (bU r 0).nonneg
    apply (norm_iteratedFDeriv_comp_le (n:=j) hU (selector_smooth hP)
      (by simp) x ((bU r _).mono hj le_rfl)
      (fun k hk le => selector_bound hP e x hk (le.trans hj))).trans
    apply (mul_le_mul (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.factorial_le hj)) hd)
      (pow_le_pow_right₀ (le_add_of_nonneg_left hh) hj) (by positivity) (by positivity)).trans
    exact le_of_eq (by unfold cost Gauge.price;ring)
  · intro t x
    change U (P (t.val,x),x) = _
    rw [eqP];exact eqU _ _

end HaefligerThurston.Fourier.Graph
