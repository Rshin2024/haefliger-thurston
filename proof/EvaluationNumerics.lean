import EvaluationMatch
/-!
# Simultaneous smooth estimates for any finite selection of differences

The high bound is linear in M, the high norm of the normalized input
tuple or any larger number ≥ 1. Taking M = 1 gives the low-error bound.
The same loss and admissible scale apply at every spatial order.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Smooth
variable {ι J I : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {s : ℝ}

def Supported (F : Maps ι J) := ∀ p x, 2 < dist x 0 → F p x = x

omit [DecidableEq ι] in
lemma Regular.support {G : Transform ι J} (h : Regular s G) (hs : s ≤ 1) : Supported (actual G) :=
  fun p x hx => (h p).2.2 x (by
    have h1 := mul_le_mul_of_nonneg_right hs p.β.property.1.le
    linarith [p.β.property.2])

omit [DecidableEq ι] in
lemma fixed_support (ι J : Type) [Fintype ι] : Supported (fixed ι J) := fun _ _ _ => rfl

lemma input_support {U : Vec ι J} (hu : ∀ i, U i ∈ region ι J 0) (D : ℕ) :
    Supported (points (translate D U)) := by
  intro p x hx
  change (change (translate D U) p).fn x = _
  rw [translate_value, vector_zero (X:=(atData p).hom ∘ U) (r:=2) (fun i => supported_box zero_le_one (hu i) p) hx,
    smul_zero,add_zero]

def Difference (G F : Space ι → Space ι) (h : ℕ) (B : ℝ) :=
  ∀ i : ι, ∃ f : Fun ι, (∀ x, value x f = G x i - F x i) ∧ All 1 h 0 B f

structure Error (n : ℕ) (G F : Maps ι J) : Prop where
  agree : Agree n G F
  left : Supported G
  right : Supported F

lemma Agree.delta {G F : Maps ι J} (h : Agree n G F) :
    ∃ W : Vec ι J, ∀ i p x, G p x i - F p x i =
      p.t.val^n * value x ((W i).val p) := by
  choose a b ha hb hk using h
  choose W hw using (show ∀ i, ∃ w, a i - b i = time ι J ^ n * w from hk)
  refine ⟨W,fun i p x => ?_⟩
  have e := congrArg (fun v : R ι J => value x (v.val p)) (hw i)
  rw [← ha,← hb]
  have k := at_time_mul (W i) p n
  exact e.trans ((congrArg (value x) k).trans (map_mul (value x) _ _))

lemma quotient_supported {G F : Maps ι J} (h : Error n G F) {W : Vec ι J}
    (hw : ∀ i p x, G p x i - F p x i = p.t.val^n * value x ((W i).val p))
    (i : ι) (p : Data ι J) : (W i).val p ∈ Smooth.ideal ι 2 := by
  intro x hx
  have e := hw i p x
  rw [h.left p x hx,h.right p x hx,sub_self] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (pow_pos p.t.property.1 n).ne'

def Estimates (k : I → ℕ) (G F : I → Maps ι J) :=
  ∃ L A : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℕ, ∃ a : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (p : Data ι J) M, 1 ≤ M → p.t.val * p.β.val⁻¹^A ≤ δ →
    Low p L → High p 1 (h+L) 0 M → ∀ j,
      Difference (G j p) (F j p) h (p.t.val^(k j) * (C * p.β.val⁻¹^a * M))

theorem finite_estimates [Fintype I] {k : I → ℕ} {G F : I → Maps ι J}
    (h : ∀ j, Error (k j) (G j) (F j)) : Estimates k G F := by
  choose W hw using fun j => (h j).agree.delta
  obtain ⟨L,c,hc,q⟩ := Uniform.common (fun b : I × ι => W b.1 b.2)
  obtain ⟨D,hD,A,hd⟩ := hc.2
  refine ⟨L,A,1/(D+1),by positivity,fun r => ?_⟩
  obtain ⟨b,hb,e⟩ := Uniform.bounds q r 0 (by positivity : 0 ≤ (8:ℝ)^(r*r))
  obtain ⟨C,hC,a,hc'⟩ := hb.2
  refine ⟨a,C,hC,fun p M hM ht hl hh j i => ?_⟩
  have hin : SmallAt p c := by
    apply (mul_le_mul_of_nonneg_left (hd p.β) p.t.property.1.le).trans
    rw [le_div_iff₀ (by positivity)] at ht
    have hn := mul_nonneg p.t.property.1.le (zero_le_one.trans (one_le_pow₀
      (Cheap.width p.β) (n:=A)))
    linarith
  obtain ⟨H,hH,hpow,he⟩ := choose_scale (ι:=ι) hM r
  have htest : Test p L c H r 0 (8^(r*r)) :=
    ⟨hin,hl,hH,fun z => by simpa using he _ L (hl z) (hh z)⟩
  have hbound : All H r 0 (b p.β) ((W j i).val p) :=
    (e (j,i) p H htest).all (zero_le_one.trans hH) (hb.nn p.β) (quotient_supported (h j) (hw j) i p)
  refine ⟨K ι (p.t.val^(k j)) * (W j i).val p, fun x => (hw j i p x).symm, fun x => ?_⟩
  have he' := (discard_weight hH (hb.nn _) hpow (by omega) (hbound x)).enlarge zero_le_one
    (mul_le_mul_of_nonneg_right (hc' p.β) (zero_le_one.trans hM))
  have hs := he'.scale (p.t.val^(k j))
  rw [abs_of_pos (pow_pos p.t.property.1 _)] at hs
  exact hs

theorem finite_low [Fintype I] {k : I → ℕ} {G F : I → Maps ι J}
    (h : ∀ j, Error (k j) (G j) (F j)) :
    ∃ L A : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℕ, ∃ a : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p : Data ι J, p.t.val * p.β.val⁻¹^A ≤ δ → Low p (r+L) →
      ∀ j, Difference (G j p) (F j p) r (p.t.val^(k j) * (C * p.β.val⁻¹^a)) := by
  obtain ⟨L,A,d,hd,q⟩ := finite_estimates h
  refine ⟨L,A,d,hd,fun r => ?_⟩
  obtain ⟨a,C,hC,e⟩ := q r
  refine ⟨a,C,hC,fun p ht hl j => ?_⟩
  simpa only [mul_one] using e p 1 le_rfl ht (hl.down (by omega)) hl j

end HaefligerThurston.Evaluation
