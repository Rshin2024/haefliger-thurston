import FactorCoordinates
import FactorConclusion

/-!
# Smooth Euclidean vector fields and their ordered jets

For a closed support, every smooth field vanishing off it has a compatible
jet. Conversely the zeroth component of every compatible jet is smooth,
and the entire jet is recovered from that field. This realizes the
abstract tensor hypotheses on the usual Euclidean source and target.
-/

noncomputable section
namespace HaefligerThurston.Factor.Coordinates
open Jets Set Metric MeasureTheory
open scoped ContDiff

variable (I : Type*) [Fintype I] [DecidableEq I]

def base : Space I →L[ℝ] Level I 0 :=
  LinearMap.toContinuousLinearMap {
    toFun x := WithLp.toLp 2 (fun _ => x)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }

def read : Level I 0 →L[ℝ] Space I :=
  PiLp.proj 2 (fun _ : Fin 0 → I => Space I) Fin.elim0

omit [DecidableEq I] in
lemma base_read (x : Level I 0) : base I (read I x) = x := by
  apply PiLp.ext
  intro t
  change x (Fin.elim0 : Fin 0 → I) = x t
  rw [Subsingleton.elim (Fin.elim0 : Fin 0 → I) t]

def components (f : Space I → Space I) : (k : ℕ) → Space I → Level I k
  | 0 => base I ∘ f
  | k+1 => uncurry I k ∘ fderiv ℝ (components f k)

variable {I} {B : Set (Space I)} {f : Space I → Space I}

lemma components_smooth (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (components I f k) := by
  induction k with
  | zero => exact (base I).contDiff.comp hf
  | succ k ih =>
    rw [components]
    exact (uncurry I k).contDiff.comp (ih.fderiv_right (by simp))

lemma components_support (hB : IsClosed B) (hs : ∀ x ∉ B, f x = 0) (k : ℕ) :
    ∀ x ∉ B, components I f k x = 0 := by
  induction k with
  | zero =>
    intro x hx
    rw [components,Function.comp_apply,hs x hx,map_zero]
  | succ k ih =>
    intro x hx
    have he : components I f k =ᶠ[nhds x] 0 := by
      filter_upwards [hB.isOpen_compl.mem_nhds (show x ∈ Bᶜ from hx)] with y hy
      exact ih _ hy
    rw [components, Function.comp_apply, he.fderiv_eq, fderiv_zero, Pi.zero_apply, map_zero]

def lift (hB : IsClosed B) (hf : ContDiff ℝ ∞ f) (hs : ∀ x ∉ B, f x = 0) :
    sections (curry I) B := by
  let p : ∀ k, C(Space I, Level I k) := fun k =>
    ⟨components I f k, (components_smooth hf k).continuous⟩
  refine ⟨p, ?_, components_support hB hs⟩
  intro k x
  change HasFDerivAt (components I f k) (curry I k (components I f (k+1) x)) x
  rw [components, Function.comp_apply, curry_uncurry]
  exact ((components_smooth hf k).differentiable (by simp) x).hasFDerivAt

def field (h : sections (curry I) B) (x : Space I) := read I (h.val 0 x)

omit [DecidableEq I] in
theorem field_smooth (h : sections (curry I) B) : ContDiff ℝ ∞ (field h) :=
  (read I).contDiff.comp (smooth h 0)

omit [DecidableEq I] in
theorem field_supported (h : sections (curry I) B) (x : Space I) (hx : x ∉ B) :
    field h x = 0 := by rw [field,supported h _ _ hx,map_zero]

theorem field_lift (hB : IsClosed B) (hf : ContDiff ℝ ∞ f) (hs : ∀ x ∉ B, f x = 0) :
    field (lift hB hf hs) = f := rfl

theorem recover_components (h : sections (curry I) B) (k : ℕ) :
    components I (field h) k = ⇑(h.val k) := by
  induction k with
  | zero => exact funext fun x => base_read I (h.val 0 x)
  | succ k ih =>
    funext x
    rw [components, ih, Function.comp_apply, (derivative h k x).fderiv, uncurry_curry]

theorem lift_field (hB : IsClosed B) (h : sections (curry I) B) :
    lift hB (field_smooth h) (field_supported h) = h := by
  apply Subtype.ext
  funext k
  exact ContinuousMap.ext (congrFun (recover_components h k))

end HaefligerThurston.Factor.Coordinates
