import SlitHomotopy

/-!
# Simultaneous kernels of projection relations

The auxiliary drawing chooses representatives in quotient tuples.
It first normalizes the tuple in the quotient, so no compatibility
of these choices with right translation or with faces is required.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open AffinePlot Placement.Linear Refinement Tail

variable {I E J H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Group H] {a : Weight I} {X : Medium a E} {n : ℕ}

namespace Medium

variable (φ : X.val →* H)

def representative (x : Fin (n+1) → H) := fun j =>
  Function.invFun φ (x j * (x (Fin.last n))⁻¹)

def projectedDrawing : Drawing H (unconstrained I H).model.A where
  label _ v := Model.red ((X.observations.project φ).f (X.affine (representative φ v)))
  right k v g := by
    have e : representative φ (fun j => v j*g) = representative φ v := by
      funext j
      simp only [representative,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
    rw [e]

theorem lift_project (h : X.Respects φ) (n : ℕ) (z : Bar X.val) :
    (projectedDrawing φ).lift n (Bar.push φ z) =
      (X.observations.project φ).linear (X.drawing.lift n z) := by
  apply Drawing.natural
  intro m v
  change Model.red ((X.observations.project φ).f (X.affine (representative φ (φ ∘ v)))) =
      (X.observations.project φ).linear (Model.red (M:=X.model) (X.affine v))
  rw [Model.Map.linear_red,← X.affine_translate v (v (Fin.last m))⁻¹]
  apply congrArg Model.red
  apply affine_respects h
  intro j
  simp only [representative,Function.comp_apply,← map_inv,← map_mul]
  exact Function.apply_invFun_apply

lemma lift_respects {φ : X.val →* H} (h : X.Respects φ) {z : Bar X.val}
    (he : Bar.push φ z = 0) (n : ℕ) : (X.observations.project φ).linear (X.drawing.lift n z) = 0 := by
  rw [← lift_project φ h,he,map_zero]

end Medium

structure TestMap (X : Medium a E) where
  target : Type
  [group : Group target]
  map : X.val →* target
  ok : X.Respects map

attribute [instance] TestMap.group

namespace TestMap

variable (F : J → TestMap X)

def relative : Assembly.Domain X.model.complex where
  fit n := X.model.grade n ⊓ ⨅ j, (X.observations.project (F j).map).linear.ker
  small _ := inf_le_left
  down n z hz := by
    refine ⟨X.model.complex.down n z hz.1,?_⟩
    apply AddSubgroup.mem_iInf.mpr
    intro j
    have e := AddSubgroup.mem_iInf.mp hz.2 j
    change (X.observations.project (F j).map).linear z = 0 at e
    change (X.observations.project (F j).map).linear (X.model.d z) = 0
    rw [← Model.Map.commute,e,map_zero]

def tests : AddSubgroup (Bar X.val) :=
  Bar.reduced X.val ⊓ ⨅ j, (Bar.push (F j).map).ker

lemma tests_closed : Bar.Closed (tests F) := by
  intro z hz
  refine ⟨Bar.reduced_closed _ _ hz.1,AddSubgroup.mem_iInf.mpr fun j =>
    Bar.kernel_closed (F j).map _ (AddSubgroup.mem_iInf.mp hz.2 j)⟩

def targetComplex : Assembly.Complex (Bar X.val) where
  chain n := Bar.grade X.val n ⊓ tests F
  d := Bar.diff X.val
  down _ _ h := ⟨Bar.diff_grade h.1,tests_closed F _ h.2⟩
  sq _ _ _ := Bar.diff_sq _

def read : Assembly.ChainMap (relative F).C (targetComplex F) where
  f := X.observations.vertices
  commute _ z _ := X.observations.vertex_diff z
  grade n z hz := by
    have h := X.observations.vertex_grade hz.1
    refine ⟨h.1,h.2,AddSubgroup.mem_iInf.mpr ?_⟩
    intro j
    have e := AddSubgroup.mem_iInf.mp hz.2 j
    change (X.observations.project (F j).map).linear z = 0 at e
    change Bar.push (F j).map (X.observations.vertices z) = 0
    rw [← Observations.vertex_project,e,map_zero]

lemma lift_grade {z : Bar X.val} (h : z ∈ (targetComplex F).chain n) :
    X.drawing.lift n z ∈ (relative F).fit n :=
  ⟨X.lift_grade h.1,AddSubgroup.mem_iInf.mpr fun j =>
    Medium.lift_respects (F j).ok (AddSubgroup.mem_iInf.mp h.2.2 j) n⟩

lemma homotopy_grade {z : X.model.A} (h : z ∈ (relative F).fit n) :
    X.homotopy z ∈ (relative F).fit (n+1) :=
  ⟨X.homotopy_grade (X.model.grade_le _ h.1),AddSubgroup.mem_iInf.mpr fun j =>
    Medium.homotopy_respects (F j).ok (AddSubgroup.mem_iInf.mp h.2 j)⟩

end TestMap
end HaefligerThurston.ThinArray.Slit
