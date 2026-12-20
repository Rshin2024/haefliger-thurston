import SlitSegment

/-!
# Straightening as a genuine simplicial prism

The parameter path and its affine replacement have identical vertex
values. Hence both terms acquire the same constant right factor on
each side face, including the face changing the final vertex.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.Medium
open AffinePlot Placement.Linear Observations
open AffinePlot.Prism (point time stamp liftFace)

variable {I E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [Group H] {a : Weight I} {n m : ℕ} (X : Medium a E)

def clock (v : Fin (m+1) → Mark n) (t : Point m) : Instant := ⟨time v t,Prism.time_mem _ _⟩

def sample (v : Fin (m+1) → Mark n) (t : Choice I m) : Choice I n := fun i => point v (t i)

def flow (x : X.Plot n) (v : Fin (m+1) → Mark n) (t : Choice I m) :=
  X.segment (x.val (sample v t)) ((X.straighten.f x).val (sample v t)) (clock v ∘ t)

lemma good_flow (x : X.Plot n) (v : Fin (m+1) → Mark n) :
    X.observations.accepts m (X.flow x v) :=
  X.smooth_segment (f:=fun t => x.val (sample v t))
    (g:=fun t => (X.straighten.f x).val (sample v t))
    (SmoothFamily.pull (f:=fun t => (x.val t).val) x.good (Prism.base v))
    (SmoothFamily.pull (f:=fun t => ((X.straighten.f x).val t).val)
      (X.straighten.f x).good (Prism.base v)) _ (stamp v).contDiff (fun _ => rfl)

def sweep (x : X.Plot n) (v : Fin (m+1) → Mark n) : X.Plot m :=
  Label.basedAt _ _ (X.good_flow x v)

lemma sweep_face (x : X.Plot n) (v : Fin (m+2) → Mark n) (j : Fin (m+2)) :
    (X.sweep x v).restrict (facePoints j) = X.sweep x (v ∘ j.succAbove) := by
  rw [sweep,Label.restrict_based,sweep]
  apply Label.based_eq 1
  intro t
  have ep : sample v (pullChoice (facePoints j) t) = sample (v ∘ j.succAbove) t :=
    funext fun _ => Prism.point_face _ _ _
  have et : clock v ∘ pullChoice (facePoints j) t = clock (v ∘ j.succAbove) ∘ t :=
    funext fun _ => Subtype.ext (Prism.time_face _ _ _)
  simp only [flow,ep,et,mul_one]

lemma at_vertex (x : X.Plot n) (j : Fin (n+1)) :
    (X.straighten.f x).val (cornerAt I j) = x.val (cornerAt I j) := by
  rw [straighten_at,blend_corner]
  rfl

lemma sweep_side (x : X.Plot (n+1)) (j : Fin (n+2)) (v : Fin (m+1) → Mark n) :
    X.sweep (x.restrict (facePoints j)) v = X.sweep x (liftFace j ∘ v) := by
  let l := j.succAbove (Fin.last n)
  apply Label.based_eq (x.val (cornerAt I l))⁻¹
  intro t
  have ep : sample (liftFace j ∘ v) t = pullChoice (facePoints j) (sample v t) :=
    funext fun _ => Prism.lifted_point _ _ _
  have eh : X.straighten.f (x.restrict (facePoints j)) =
      (X.straighten.f x).restrict (facePoints j) :=
    X.straighten.pull x j.succAbove
  dsimp only [flow]
  rw [eh,Label.restricted,Label.restricted,ep]
  have ev : (fun _ : I => facePoints j (Fin.last n)) = cornerAt I l := rfl
  rw [ev,X.at_vertex,segment_right]
  rfl

lemma sweep_low (x : X.Plot n) : X.sweep x low = x := by
  apply Eq.trans _ x.based_self
  apply Label.based_eq 1
  intro t
  have e : sample low t = t := funext fun _ => Prism.point_low _
  dsimp only [flow]
  rw [e,segment_start _ _ _ _ (fun _ => Prism.time_low _),mul_one]

lemma sweep_high (x : X.Plot n) : X.sweep x high = X.straighten.f x := by
  apply Eq.trans _ (X.straighten.f x).based_self
  apply Label.based_eq 1
  intro t
  have e : sample high t = t := funext fun _ => Prism.point_high _
  dsimp only [flow]
  rw [e,segment_end _ _ _ _ (fun _ => Prism.time_high _),mul_one]

def track : Track X.straighten where
  walk x v := X.sweep x v
  face := X.sweep_face
  side := X.sweep_side
  start := X.sweep_low
  finish := X.sweep_high

variable {X} {φ : X.val →* H}

lemma sweep_respects (h : X.Respects φ) {x y : X.Plot n}
    (e : (X.observations.project φ).f x = (X.observations.project φ).f y)
    (v : Fin (m+1) → Mark n) :
    (X.observations.project φ).f (X.sweep x v) =
      (X.observations.project φ).f (X.sweep y v) := by
  have he (t : Choice I m) : φ (X.flow x v t) = φ (X.flow y v t) :=
    X.segment_respects h (project_eq.mp e _) (project_eq.mp (straighten_respects h e) _) _
  apply project_eq.mpr
  intro t
  change φ (X.flow x v t * (X.flow x v _)⁻¹) = φ (X.flow y v t * (X.flow y v _)⁻¹)
  rw [map_mul,map_mul,map_inv,map_inv,he,he]

end HaefligerThurston.ThinArray.Slit.Medium
