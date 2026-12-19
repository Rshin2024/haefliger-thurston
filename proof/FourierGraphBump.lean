import FourierGraphTransfers
/-!
# Smooth one-dimensional cutoffs with exact inner and outer collars
-/
noncomputable section
namespace HaefligerThurston.Fourier.Graph
open Smooth AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff

variable {ι : Type} [Fintype ι]

open Real

def circle (x : ℝ) := (x : UnitAddCircle)
def collar (c r : ℝ) (s : UnitAddCircle) := ∃ x, circle x=s ∧ |x-c|≤r

lemma integers {x y : ℝ} (e : circle x = circle y) : ∃ k : ℤ, (k:ℝ)=x-y := by
  have h : ((x-y : ℝ):UnitAddCircle)=0 := by rw [AddCircle.coe_sub];exact sub_eq_zero.mpr e
  obtain ⟨k,w⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp h
  exact ⟨k,by simpa only [zsmul_eq_mul,mul_one] using w⟩

lemma unique {x y : ℝ} (e : circle x=circle y) (h : |x-y|<1) : x=y := by
  obtain ⟨k,hk⟩ := integers e
  rw [←hk] at h
  have he : |k| < 1 := by exact_mod_cast h
  have hz : k=0 := by have := abs_lt.mp he;omega
  exact sub_eq_zero.mp (by rw [←hk,hz,Int.cast_zero])

lemma circle_sub (x : ℝ) (k : ℤ) : circle (x-k)=circle x := by
  have h : ((k:ℝ):UnitAddCircle)=0 :=
    (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨k,by simp⟩
  rw [circle,circle,AddCircle.coe_sub,h,sub_zero]

def smoothCut (c r x : ℝ) := smoothTransition (((2*r)^2-(x-c)^2)/(3*r^2))

lemma smooth_Cut (c r : ℝ) : ContDiff ℝ ∞ (smoothCut c r) :=
  smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2)).div_const _)

lemma cut_one {x c r : ℝ} (hr : 0<r) (h : |x-c|≤r) : smoothCut c r x=1 := by
  apply smoothTransition.one_of_one_le
  apply (le_div_iff₀ (by positivity : 0 < 3*r^2)).mpr
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at he
  linarith

lemma cut_zero {x c r : ℝ} (hr : 0<r) (h : 2*r≤|x-c|) : smoothCut c r x=0 := by
  apply smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  have he := pow_le_pow_left₀ (by positivity : 0≤2*r) h 2
  rw [sq_abs] at he
  linarith

def button (c r : ℝ) (s : UnitAddCircle) : Set.Icc (0:ℝ) 1 :=
  if h : collar c (2*r) s then
    ⟨smoothCut c r h.choose,smoothTransition.nonneg _,smoothTransition.le_one _⟩
  else ⟨0,le_rfl,zero_le_one⟩

lemma formula {c r x : ℝ} (hr : 0<r) (he : r ≤ 1/8) (h : |x-c|<3/4) :
    (button c r (circle x)).val=smoothCut c r x := by
  rw [button]
  split
  next v =>
    have ht := v.choose_spec.2
    have hx := unique v.choose_spec.1 (by
      have h₀ := abs_lt.mp h
      have h₁ := abs_le.mp ht
      rw [abs_lt];constructor <;> linarith)
    simp only [hx]
  next v =>
    have hu : 2*r≤|x-c| := le_of_not_gt (fun e => v ⟨x,rfl,e.le⟩)
    exact (cut_zero hr hu).symm

end HaefligerThurston.Fourier.Graph
