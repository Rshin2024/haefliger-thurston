import FiniteSlotGlobal

/-!
# The unmarked finite-slot model and constant right normalizations
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Rapid Set Filter Metric
open AffinePlot (Point Param corner last bary bary_corner bary_comp bary_identity interpolate
  facePoints only_point)
open Placement.Linear
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k m n : ℕ}
  {f g : Point n → Equiv.Perm E}

def Valid (f : Point n → Equiv.Perm E) :=
  ∃ F : Param n → Equiv.Perm E, Global F ∧ ∀ t : Point n, F t.val = f t

lemma Valid.mul (h : Valid f) (k : Valid g) : Valid (f*g) := by
  obtain ⟨F,hF,e⟩ := h
  obtain ⟨G,hG,d⟩ := k
  exact ⟨_,hF.mul hG,fun t => congrArg₂ (· * ·) (e t) (d t)⟩

lemma Valid.inv (h : Valid f) : Valid f⁻¹ := by
  obtain ⟨F,hF,e⟩ := h
  exact ⟨_,hF.inv,fun t => congrArg Inv.inv (e t)⟩

lemma Valid.atTime (h : Valid f) (t : Point n) : Valid (fun _ : Point m => f t) := by
  obtain ⟨F,hF,e⟩ := h
  exact ⟨_,hF.atTime t.val,fun _ => e t⟩

lemma Valid.pull (h : Valid f) (v : Fin (m+1) → Point n) :
    Valid (fun t => f (bary v t)) := by
  obtain ⟨F,hF,e⟩ := h
  exact ⟨_,hF.pre (interpolate v),fun t => e (bary v t)⟩

lemma Valid.continuous (h : Valid f) : Continuous (fun p : Point n × E => f p.1 p.2) := by
  obtain ⟨F,hF,e⟩ := h
  have he : (fun p : Point n × E => f p.1 p.2) =
      (fun p : Point n × E => F p.1.val p.2) := funext fun z => by rw [e]
  rw [he]
  exact hF.smooth.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    continuous_snd)

lemma Valid.smooth (h : Valid f) (t : Point n) : ContDiff ℝ ∞ (⇑(f t)) := by
  obtain ⟨F,hF,e⟩ := h
  rw [← e]
  exact hF.smooth.comp (contDiff_const.prodMk contDiff_id)

lemma Valid.one : Valid (1 : Point n → Equiv.Perm E) :=
  ⟨_,Global.one,fun _ => rfl⟩

structure Plot (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) where
  val : Point n → Equiv.Perm E
  valid : Valid val
  based : val (last n) = 1

namespace Plot

@[ext] lemma ext {x y : Plot E n} (h : ∀ t, x.val t = y.val t) : x = y := by
  cases x;cases y;congr
  exact funext h

def base : Plot E n := ⟨1,Valid.one,rfl⟩

lemma vertex (x : Plot E 0) : x = base :=
  ext (fun t => (congrArg x.val (only_point t)).trans x.based)

def normalize (f : Point n → Equiv.Perm E) (h : Valid f) : Plot E n where
  val t := f t * (f (last n))⁻¹
  valid := h.mul (h.inv.atTime _)
  based := mul_inv_cancel _

lemma normalized (x : Plot E n) : normalize x.val x.valid = x := by
  apply ext
  intro t
  simp only [normalize,x.based,inv_one,mul_one]

lemma normalize_eq (h : Valid f) (k : Valid g)
    (e : ∃ u : Equiv.Perm E, ∀ t, f t = g t * u) : normalize f h = normalize g k := by
  obtain ⟨u,hu⟩ := e
  apply ext
  intro t
  simp only [normalize,hu,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]

def pull (x : Plot E n) (v : Fin (m+1) → Point n) := normalize _ (x.valid.pull v)

lemma pull_apply (x : Plot E n) (v : Fin (m+1) → Point n) (t : Point m) :
    (x.pull v).val t = x.val (bary v t) * (x.val (v (Fin.last m)))⁻¹ := by
  simp only [pull,normalize,last,bary_corner]

lemma pull_normalize (h : Valid f) (v : Fin (m+1) → Point n) :
    (normalize f h).pull v = normalize _ (h.pull v) := by
  apply normalize_eq
  exact ⟨(f (last n))⁻¹,fun _ => rfl⟩

lemma pull_comp (x : Plot E n) (v : Fin (m+1) → Point n) (u : Fin (k+1) → Point m) :
    (x.pull v).pull u = x.pull (fun i => bary v (u i)) := by
  rw [show x.pull v = normalize _ (x.valid.pull v) from rfl,pull_normalize]
  apply normalize_eq
  exact ⟨1,fun _ => by simp [bary_comp]⟩

lemma pull_id (x : Plot E n) : x.pull corner = x := by
  apply ext
  intro t
  rw [pull_apply,bary_identity,show corner (Fin.last n) = last n from rfl,x.based,inv_one,mul_one]

lemma pull_base (v : Fin (m+1) → Point n) : (base : Plot E n).pull v = base := by
  apply ext
  intro t
  rw [pull_apply]
  exact mul_inv_cancel _

end Plot

abbrev model (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Model where
  obj n := Plot E n
  base _ := Plot.base
  vertex := Plot.vertex
  pull x v := x.pull (corner ∘ v)
  identity x := x.pull_id
  base_pull _ := Plot.pull_base _
  comp x f g := by
    rw [Plot.pull_comp]
    simp only [Function.comp_def,bary_corner]

end HaefligerThurston.FiniteSlot
