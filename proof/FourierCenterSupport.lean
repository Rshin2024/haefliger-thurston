import FourierCenterFaces
import WallCentralControl
/-!
# Symmetry before and after centering

Translation invariance remains meaningful outside every numerical
budget. These identities supply the dormant levels of the tests.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Center
open Smooth Prefix Prefix.Graded Prefix.Torus Wall.Tuples Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n m : ℕ}
  {S : Set (Space ι)} {x y : High ι H n} {u v : Low ι H n}

lemma support_inv {x : F ι H m} (hx : supported S x) : supported S x⁻¹ :=
  fun f hf => (hx f hf).inv

lemma support_lower (hx : supported S x) : supported S (lower ι H n x) :=
  fun f hf => (hx f hf).lower _

omit [DecidableEq ι] in
lemma support_section (t : ℝ) (hu : supported S u) (hv : supported S v) :
    supported S (Stage.corrected t u v) := fun f hf => Stage.corrected_fixed (hu f hf) (hv f hf) t

lemma support_zero (t : ℝ) (hu : supported S u) : supported S (zeroSection t u) :=
  support_section t (supported_one S) hu

lemma support_top_mul (b : Layer ι H m) {z w : b.space}
    (a : InSpace S (top b z)) (d : InSpace S (top b w)) :
    InSpace S (top b (z*w)) := by
  rw [top_mul];exact a.add d

variable (b : UpperBlock ι H n)

lemma support_first (t : ℝ) (hx : supported S x) : InSpace S (top b (first b t x)) := by
  apply (support_iff b _).mp
  rw [inject_first]
  exact supported_mul hx (support_inv (support_zero t (support_lower hx)))

lemma support_ref (t : ℝ) (hu : supported S u) : InSpace S (top b (ref b t u)) := by
  have h : InSpace S (Stage.field t u) := fun f hf => Stage.field_fixed (hu f hf) _
  rw [top,ref_top]
  exact h.smul _

lemma support_anti (t : ℝ) (hu : supported S u) : InSpace S (top b (anti b t u)) := by
  apply (support_iff b _).mp
  rw [anti,inject_reverse]
  exact support_inv ((support_iff b _).mpr (support_ref b t hu))

lemma support_join {z : b.space} (t : ℝ) (hz : InSpace S (top b z)) (hu : supported S u) :
    supported S (join b t z u) :=
  supported_mul ((support_iff b z).mpr hz) (support_zero t hu)

lemma support_hull {A : Set (High ι H n)} (t : ℝ) (u : ∀ x ∈ A, supported S x) :
    ∀ x ∈ hull b t A, supported S x := by
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := in_rectangle b hx
  exact support_join b t (support_first b t (u _ hy)) (support_lower (u _ hz))

lemma support_center {A : Set (High ι H n)} (t : ℝ) (a : ∀ x ∈ A, supported S x)
    (hu : u ∈ baseOf b t A) :
    ∀ z ∈ axesOf b t A, InSpace S (top b (z*(coords b t).anti u)) := by
  obtain ⟨y,hy,rfl⟩ := hu
  rintro _ ⟨x,hx,rfl⟩
  exact support_top_mul b (support_first b t (a x hx)) (support_anti b t (support_lower (a y hy)))

lemma support_restore {V : Set b.space} {U : Set (Low ι H n)} (t : ℝ)
    (a : ∀ z ∈ V, InSpace S (top b z)) (d : ∀ x ∈ U, supported S x) (hu : u ∈ U) :
    ∀ x ∈ output b t V u U, supported S x := by
  rintro _ ⟨⟨z,c⟩,⟨⟨w,hw,hz⟩,hc⟩,rfl⟩
  change _ = z at hz;subst z
  exact support_join b t (support_top_mul b (a _ hw) (support_ref b t (d u hu))) (d c hc)

end HaefligerThurston.Fourier.Center
