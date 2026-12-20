import EvaluationInputs
import EvaluationODE
/-!
# Finite products across the different evaluated alphabets
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Smooth
variable {ι J : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {s t : ℝ}
  {G F : Transform ι J}

omit [DecidableEq ι] in
lemma Regular.enlarge (h : Regular s G) (he : s ≤ t) : Regular t G :=
  fun p => ⟨(h p).1,(h p).2.1,fun x hx => (h p).2.2 x
    ((add_le_add_right (mul_le_mul_of_nonneg_right he p.β.property.1.le) _).trans_lt hx)⟩

def Good (s : ℝ) (n : ℕ) (G : Transform ι J) :=
  Regular s G ∧ Agree n (actual G) (fixed ι J)

lemma translated (n : ℕ) (W : Vec ι J) :
    Agree n (points (translate n W)) (fixed ι J) := by
  intro i
  refine ⟨translate n W i,(chart ι J).coord i,?_,fun _ _ => rfl, W i,?_⟩
  · intro p x
    exact (vector_value ((atData p).hom ∘ translate n W) x i).symm
  · apply Subtype.ext; funext p; apply Subtype.ext; funext x
    change x i + ((time ι J ^ n * W i).val p).val x - x i = _
    rw [add_sub_cancel_left]

lemma description (h : Good s n G) :
    ∃ W : Vec ι J, (∀ i, W i ∈ region ι J s) ∧ actual G = points (translate n W) := by
  obtain ⟨W,hw⟩ := h.2.delta
  refine ⟨W,?_,?_⟩
  · intro i p x hx
    have e := hw i p x
    change G p x i - x i = _ at e
    rw [(h.1 p).2.2 x hx,sub_self] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (pow_pos p.t.property.1 n).ne'
  · funext p x
    ext i
    unfold points
    rw [translate_value,PiLp.add_apply,PiLp.smul_apply,vector_value]
    exact (sub_eq_iff_eq_add'.mp (hw i p x))

lemma Good.mul (hs : s ≤ 1) (h : Good s n G) (k : Good s n F) : Good s n (G*F) := by
  obtain ⟨U,hu,hg⟩ := description h
  obtain ⟨V,_,hf⟩ := description k
  let W := face n U V (fun i => region_le hs (hu i))
  have e : actual (G*F) = points (translate n W) := by
    funext p x
    change actual G p (actual F p x) = _
    rw [hg,hf]
    exact (face_value n U V _ p x).symm
  exact ⟨h.1.mul k.1,e.symm ▸ translated n W⟩

lemma Good.error (hs : s ≤ 1) (h : Good s n G) :
    Error n (actual G) (fixed ι J) := ⟨h.2,h.1.support hs,fixed_support _ _⟩

lemma Good.prod (hs : s ≤ 1) {I : Type} (f : I → Transform ι J)
    (h : ∀ i, Good s n (f i)) (l : List I) : Good s n (l.map f).prod := by
  induction l with
  | nil =>
    refine ⟨Regular.one _ _ _,fun i => ?_⟩
    exact ⟨(chart ι J).coord i,(chart ι J).coord i,fun _ _ => rfl,fun _ _ => rfl,Cong.refl _ _ _⟩
  | cons a l ih => exact Good.mul hs (h a) ih

end HaefligerThurston.Evaluation
