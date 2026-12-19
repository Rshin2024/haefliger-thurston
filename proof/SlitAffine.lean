import SlitObserveModel

/-!
# Affine replacement on the smooth tail model

The replacement is normalized only after interpolation. Its value at
a vertex is the original tuple entry multiplied on the right by the
inverse of the final entry.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.Medium
open AffinePlot Placement.Linear Observations

variable {I E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [Group H] {a : Weight I} {n m : ℕ} (X : Medium a E)

def affine (x : Fin (n+1) → X.val) : X.Plot n :=
  Label.basedAt X.observations (X.blend x) (SmoothFamily.affine (fun j => (x j).val))

lemma affine_at (x : Fin (n+1) → X.val) (t : Choice I n) :
    (X.affine x).val t = X.blend x t * (x (Fin.last n))⁻¹ := by
  change _ * (X.blend x (cornerAt I (Fin.last n)))⁻¹ = _
  rw [blend_corner]

lemma affine_vertices (x : Fin (n+1) → X.val) :
    (X.affine x).vertices = fun j => x j * (x (Fin.last n))⁻¹ := by
  funext j
  rw [Label.vertices,affine_at,blend_corner]

lemma affine_translate (x : Fin (n+1) → X.val) (g : X.val) :
    X.affine (fun j => x j * g) = X.affine x := by
  apply Label.ext
  intro t
  rw [affine_at,affine_at,blend_right,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]

lemma affine_pull (x : Fin (n+1) → X.val) (v : Fin (m+1) → Fin (n+1)) :
    (X.affine x).restrict (corner ∘ v) = X.affine (x ∘ v) := by
  apply Label.ext
  intro t
  rw [Label.restricted,affine_at,affine_at,affine_at,blend_select]
  change X.blend (x ∘ v) t * _ * (X.blend x (cornerAt I (v (Fin.last m))) * _)⁻¹ = _
  rw [blend_corner,mul_inv_rev,inv_inv,← mul_assoc,inv_mul_cancel_right]
  rfl

lemma affine_one (n : ℕ) : X.affine (fun _ : Fin (n+1) => 1) = X.model.base n := by
  apply Label.ext
  intro t
  rw [affine_at,blend_const,mul_inv_cancel]
  rfl

def straighten : Model.Map X.model X.model where
  f x := X.affine x.vertices
  based n := X.affine_one n
  pull x v := by
    change X.affine (x.restrict (corner ∘ v)).vertices =
      (X.affine x.vertices).restrict (corner ∘ v)
    rw [Label.vertices_restrict,affine_translate,affine_pull]
    rfl

lemma straighten_at (x : X.Plot n) (t : Choice I n) :
    (X.straighten.f x).val t = X.blend x.vertices t := by
  change (X.affine x.vertices).val t = _
  have e : x.vertices (Fin.last n) = 1 := x.based
  rw [affine_at,e,inv_one,mul_one]

variable {X} {φ : X.val →* H}

lemma project_eq {x y : X.Plot n} :
    (X.observations.project φ).f x = (X.observations.project φ).f y ↔
      ∀ t, φ (x.val t) = φ (y.val t) :=
  ⟨fun e t => congrArg (fun z : (unconstrained I H).Label n => z.val t) e,
    fun e => Label.ext e⟩

lemma affine_respects (h : X.Respects φ) {x y : Fin (n+1) → X.val}
    (he : ∀ j, φ (x j) = φ (y j)) :
    (X.observations.project φ).f (X.affine x) = (X.observations.project φ).f (X.affine y) := by
  apply project_eq.mpr
  intro t
  rw [affine_at,affine_at,map_mul,map_mul,map_inv,map_inv,h x y t he,he]

lemma straighten_respects (h : X.Respects φ) {x y : X.Plot n}
    (he : (X.observations.project φ).f x = (X.observations.project φ).f y) :
    (X.observations.project φ).f (X.straighten.f x) =
      (X.observations.project φ).f (X.straighten.f y) :=
  affine_respects h (x:=x.vertices) (y:=y.vertices)
    (fun j => project_eq.mp he (cornerAt I j))

end HaefligerThurston.ThinArray.Slit.Medium
