import FiniteCritical.RapidConjugation

/-! Changing charts preserves the small displacement bound up to a polynomial
in the two positive-order chart bounds. The order on the small element does
not increase. -/
noncomputable section
namespace FiniteOrderTools.Rapid
open Filter Metric Topology
open scoped ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A B ε : ℝ} {x : E} {D : Set E} {u : Diff E} {n : ℕ}

lemma drift_bound {f : E → F} (hf : ContDiff ℝ ∞ f)
    (hc : Convex ℝ D) (hx : x ∈ D) (hy : act u x ∈ D)
    (ha : ∀ y ∈ D, At (fderiv ℝ f) n y A)
    (hv : At (move u) n x ε) :
    At (drift f u) n x (cost n*A*(ε+1)^n*ε) := by
  have hA := (ha _ hx).nonneg
  have he := hv.nonneg
  intro i hi
  apply (drift_norm i hf hc hx hy (fun y h => (ha y h).mono hi le_rfl) (hv.mono hi le_rfl)).trans
  have hk := cost_nonneg n
  exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right (cost_mono hi) hA)
    (pow_le_pow_right₀ (le_add_of_nonneg_left he) hi) (by positivity) (by positivity)) he

lemma move_conj (g u : Diff E) : move (g * u * g⁻¹) = drift (act g) u ∘ act g⁻¹ := by
  funext p
  simp only [move,act,drift,Pi.sub_apply,Function.comp_apply,id_eq,mul_smul,smul_inv_smul]

lemma vanished {f : E → F} (h : f =ᶠ[𝓝 x] 0) (n : ℕ) : At f n x 0 := by
  intro i _
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ h i).eq_of_nhds]
  simp

def Fixes (D : Set E) (u : Diff E) := ∀ x ∉ D, act u x = x

lemma Fixes.mapsTo (h : Fixes D u) : Set.MapsTo (act u) D D := by
  intro x hx
  by_contra hn
  have he := h _ hn
  have hi : act u x = x := MulAction.injective u he
  exact hn (hi.symm ▸ hx)

lemma Fixes.inv (h : Fixes D u) : Fixes D u⁻¹ := by
  intro p hp
  have he := h p hp
  change u⁻¹ • p = p
  rw [←he]
  exact (inv_smul_smul _ _).trans he.symm

lemma Fixes.mul {v : Diff E} (h : Fixes D u) (k : Fixes D v) : Fixes D (u*v) := by
  intro p hp
  rw [acts,Function.comp_apply,k p hp,h p hp]

lemma Fixes.conj (h : Fixes D u) (g : Diff E) {p : E} (hp : act g⁻¹ p ∉ D) :
    act (g*u*g⁻¹) p = p := by
  rw [acts,Function.comp_apply,acts,Function.comp_apply,h _ hp]
  exact smul_inv_smul _ _

lemma Fixes.off (hc : IsClosed D) (h : Fixes D u) (hp : x ∉ D) :
    At (move u) n x 0 := by
  apply vanished
  filter_upwards [hc.isOpen_compl.mem_nhds hp] with y hy
  exact sub_eq_zero.mpr (h y hy)

def loss (n : ℕ) (A B ε : ℝ) := n.factorial*(cost n*A*(ε+1)^n*ε)*(B+1)^n

theorem Size.conjugate (hu : Size (move u) n ε) (g : Diff E)
    (hd : IsClosed D) (hc : Convex ℝ D) (hs : Fixes D u)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ y ∈ D, At (fderiv ℝ (act g)) n y A)
    (l : ∀ y ∈ D, At (fderiv ℝ (act g⁻¹)) n (act g y) B) :
    Size (move (g*u*g⁻¹)) n (loss n A B ε) := by
  have he := (hu 0).nonneg
  have hk := cost_nonneg n
  intro p
  by_cases hp : act g⁻¹ p ∈ D
  · have hy := hs.mapsTo hp
    have ha' := drift_bound (smooth g) hc hp hy h (hu _)
    have hl := l _ hp
    rw [show act g (act g⁻¹ p) = p from smul_inv_smul g p] at hl
    have hD (i : ℕ) (hi : 1 ≤ i) (e : i ≤ n) :
        ‖iteratedFDeriv ℝ i (act g⁻¹) p‖ ≤ (B+1)^i := by
      apply le_trans _ (le_self_pow₀ (le_add_of_nonneg_left hb) (by omega : i ≠ 0))
      cases i with
      | zero => omega
      | succ i =>
        rw [←norm_iteratedFDeriv_fderiv]
        exact (hl _ (by omega)).trans (le_add_of_nonneg_right zero_le_one)
    rw [move_conj]
    intro i hi
    apply (norm_iteratedFDeriv_comp_le (n:=i) (smooth_drift (smooth g) u) (smooth g⁻¹)
      (by simp) p (ha'.mono hi le_rfl) (fun j hj e => hD j hj (e.trans hi))).trans
    have hf : (i.factorial:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hi
    exact mul_le_mul (mul_le_mul_of_nonneg_right hf ha'.nonneg)
      (pow_le_pow_right₀ (le_add_of_nonneg_left hb) hi) (by positivity) (by positivity)
  · have hv : move (g*u*g⁻¹) =ᶠ[𝓝 p] 0 := by
      filter_upwards [((smooth g⁻¹).continuous.continuousAt (x:=p))
        (hd.isOpen_compl.mem_nhds hp)] with y hy
      exact sub_eq_zero.mpr (hs.conj g hy)
    exact (vanished hv n).mono le_rfl (by unfold loss; positivity)

end FiniteOrderTools.Rapid
