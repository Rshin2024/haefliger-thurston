import WidthBounds

/-! The coefficient algebra of moderate families with coordinate derivations. -/
noncomputable section
namespace HaefligerThurston.Width
open Filter Metric Topology
open scoped ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma bound_of_fixed (f : Smooth.Fun ι) : Bound 0 (fun _ => f) := by
  intro K hk
  obtain ⟨c,hc⟩ := hk.exists_bound_of_continuousOn (Smooth.smooth f).continuous.continuousOn
  refine ⟨max c 0,le_max_right _ _,fun p x hx => ?_⟩
  rw [pow_zero,mul_one]
  exact le_trans (by rw [Real.norm_eq_abs]; exact le_rfl : |ev p x (fun _ => f)| ≤ ‖f.val x‖)
    ((hc x hx).trans (le_max_left _ _))

lemma growth_fixed (f : Smooth.Fun ι) : Growth 0 (fun _ => f) := by
  intro n
  induction n generalizing f with
  | zero => exact bound_of_fixed _
  | succ n ih =>
    rw [UpTo]
    exact ⟨bound_of_fixed f,fun i => (ih ((Smooth.chart ι).d i f)).weaken (by decide)⟩

def scalar (ι : Type) [Fintype ι] (u : Param → ℝ) : Family ι := fun p =>
  ⟨fun _ => u p,show ContDiff ℝ ∞ (fun _ : Smooth.Space ι => u p) from contDiff_const⟩

lemma scalar_d (u : Param → ℝ) (i : ι) : (base ι).d i (scalar ι u) = 0 := by
  funext p; apply Subtype.ext;funext x
  change fderiv ℝ (fun _ : Smooth.Space ι => u p) x (Smooth.unit i) = 0
  rw [fderiv_fun_const];rfl

lemma scalar_growth (ι : Type) [Fintype ι] [DecidableEq ι] (u : Param → ℝ) (b : ℕ)
    (c : ℝ) (hc : 0 ≤ c) (h : ∀ p, |u p| * p.val^b ≤ c) :
    Growth b (scalar ι u) := by
  have hv : Bound b (scalar ι u) := fun _ _ => ⟨c,hc,fun p _ _ => h p⟩
  rintro (_|n)
  · exact hv
  · rw [UpTo]
    refine ⟨hv,fun i => ?_⟩
    rw [scalar_d]
    exact (growth_fixed (0 : Smooth.Fun ι) n).weaken (Nat.zero_le _)

def moderate (ι : Type) [Fintype ι] [DecidableEq ι] : Subalgebra ℚ (Family ι) where
  carrier := {f | ∃ b, Growth b f}
  add_mem' := by
    rintro f g ⟨a,h⟩ ⟨b,k⟩
    exact ⟨_,h.add k⟩
  mul_mem' := by
    rintro f g ⟨a,h⟩ ⟨b,k⟩
    exact ⟨_,h.mul k⟩
  algebraMap_mem' r := ⟨0,growth_fixed (algebraMap ℚ (Smooth.Fun ι) r)⟩

abbrev Ring (ι : Type) [Fintype ι] [DecidableEq ι] := ↥(moderate ι)

lemma d_mem (i : ι) (f : Ring ι) : (base ι).d i f.val ∈ moderate ι := by
  obtain ⟨b,h⟩ := f.property
  exact ⟨b+1,h.next i⟩

def total (i : ι) : Derivation ℚ (Ring ι) (Ring ι) :=
  let F : Ring ι →ₗ[ℚ] Ring ι := {
    toFun f := ⟨(base ι).d i f.val,d_mem i f⟩
    map_add' u v := Subtype.ext (map_add ((base ι).d i) u.val v.val)
    map_smul' q f := Subtype.ext (map_smul ((base ι).d i).toLinearMap q f.val) }
  Derivation.mk' (R:=ℚ) (A:=Ring ι) (M:=Ring ι) F (fun (f g : Ring ι) =>
    Subtype.ext (Derivation.leibniz ((base ι).d i) f.val g.val))

def chart (ι : Type) [Fintype ι] [DecidableEq ι] : Chart ι (Ring ι) where
  d := total
  coord i := ⟨(base ι).coord i,0,growth_fixed ((Smooth.chart ι).coord i)⟩
  commute i j u := Subtype.ext ((base ι).commute i j u.val)
  onCoord i j := by
    apply Subtype.ext
    change (base ι).d i ((base ι).coord j) = _
    rw [(base ι).onCoord];split <;> rfl

end HaefligerThurston.Width
