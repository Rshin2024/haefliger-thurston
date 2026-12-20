import FiniteDirect.StripAffine
import FiniteDirect.AffinePlotStairChain

/-! The same staircase subdivision on any object admitting affine pullbacks. -/
noncomputable section
namespace FiniteOrderTools.Strip.Affine
open AffinePlot AffinePlot.Stairs Refinement.Tuples Finsupp

variable {X : Obj} {m n : ℕ} (f : Affine X)

def draw (x : X.simplex n) (m : ℕ) : Raw (Point n) →+ X.Ch m :=
  render (fun v => X.gen (f.read v x))

lemma draw_vector (x : X.simplex n) (v : V m → Point n) :
    f.draw x m (word (List.ofFn v)) = X.gen (f.read v x) := render_vector _ v

lemma draw_standard (x : X.simplex n) :
    f.draw x n (standard n) = X.gen x := by rw [standard,draw_vector,f.read_id]

lemma draw_d (x : X.simplex n) (m : ℕ) (z : Raw (Point n)) :
    X.d m (f.draw x (m+1) z) = f.draw x m (boundary _ z) := by
  apply render_boundary (fun v => X.gen (f.read v x)) (fun v => X.gen (f.read v x))
    (X.d m).toAddMonoidHom _ z
  intro v
  simp only [LinearMap.toAddMonoidHom_coe,Obj.d_gen,face_read,Function.comp_def]

lemma draw_pull (x : X.simplex n) (v : V m → Point n) (p : ℕ) (z : Raw (Point m)) :
    f.draw x p (reindex (bary v) z) = f.draw (f.read v x) p z := by
  rw [draw,draw,render_map]
  simp only [f.comp,Function.comp_def]

lemma draw_face (x : X.simplex (n+1)) (i : Fin (n+2)) (p : ℕ) (z : Raw (Point n)) :
    f.draw x p (reindex (bary (facePoints i)) z) = f.draw (X.face i x) p z := by
  rw [draw_pull,Obj.face,←f.vertex]
  rfl

def divide (n k : ℕ) : X.Ch n →ₗ[ℤ] X.Ch n :=
  linearCombination ℤ (fun x => f.draw x n (mesh n k (standard n)))

def track (n k : ℕ) : X.Ch n →ₗ[ℤ] X.Ch (n+1) :=
  linearCombination ℤ (fun x => f.draw x (n+1) (hom n k (n+1) (standard n)))

lemma divide_gen (x : X.simplex n) (k : ℕ) :
    f.divide n k (X.gen x) = f.draw x n (mesh n k (standard n)) := by
  rw [divide,Obj.gen,linearCombination_single,one_smul]

lemma track_gen (x : X.simplex n) (k : ℕ) :
    f.track n k (X.gen x) = f.draw x (n+1) (hom n k (n+1) (standard n)) := by
  rw [track,Obj.gen,linearCombination_single,one_smul]

theorem divide_d (z : X.Ch (n+1)) (k : ℕ) :
    X.d n (f.divide (n+1) k z) = f.divide n k (X.d n z) := by
  apply Obj.on_support ((X.d n).comp (f.divide (n+1) k)) ((f.divide n k).comp (X.d n)) z
  intro x _
  rw [LinearMap.comp_apply,LinearMap.comp_apply,divide_gen,draw_d,mesh_boundary,
    standard_boundary,Obj.d_gen]
  simp only [map_sum,map_zsmul,←mesh_affine,draw_face,divide_gen]

lemma track_d_gen (x : X.simplex (n+1)) (k : ℕ) :
    X.d (n+1) (f.track (n+1) k (X.gen x)) + f.track n k (X.d n (X.gen x)) =
      f.divide (n+1) k (X.gen x) - X.gen x := by
  have e := congrArg (f.draw x (n+1)) (hom_boundary k (n+1) (standard_length (n+1)))
  rw [map_add,map_sub,draw_standard] at e
  rw [track_gen,draw_d,divide_gen,←e,add_right_inj,Obj.d_gen,standard_boundary]
  simp only [map_sum,map_zsmul,←hom_affine,draw_face,track_gen]

theorem track_d (z : X.Ch (n+1)) (k : ℕ) :
    X.d (n+1) (f.track (n+1) k z) + f.track n k (X.d n z) = f.divide (n+1) k z - z := by
  have e := Obj.on_support ((X.d (n+1)).comp (f.track (n+1) k) + (f.track n k).comp (X.d n))
    (f.divide (n+1) k - LinearMap.id) z
  simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply] at e
  exact e (fun x _ => f.track_d_gen x k)

end FiniteOrderTools.Strip.Affine
