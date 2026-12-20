import SlitSection

/-!
# Homotopy from the affine section of the vertex chain to the identity

The two parts of the homotopy preserve every relation compatible with
averaging separately. Hence the same homotopy works on intersections
of any number of the corresponding kernels.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open AffinePlot Placement.Linear Refinement Tail

variable {I E G H V : Type} [Group G] [Group H] [AddCommGroup V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {a : Weight I} {n : ℕ}

lemma descend_zero {M N : Model} (F : Model.Map M N) (u : M.A →+ V)
    (h : ∀ k (x y : M.obj k), F.f x = F.f y → u (Model.gen x) = u (Model.gen y))
    {z : M.A} (e : F.linear z = 0) : u z = 0 := by
  let lift (k : ℕ) (v : N.obj k) : M.obj k :=
    have : Nonempty (M.obj k) := ⟨M.base k⟩
    Function.invFun (F.f (n:=k)) v
  let D := Model.extend (M:=N) (fun k v => u (Model.gen (lift k v)))
  have he : u z = D (F.linear z) := by
    apply Model.on_gen (g:=D.comp F.linear)
    intro k x
    rw [AddMonoidHom.comp_apply,Model.Map.linear_gen]
    change _ = Model.extend _ _
    rw [Model.extend_gen]
    apply h
    have : Nonempty (M.obj k) := ⟨M.base k⟩
    exact Function.apply_invFun_apply.symm
  rwa [e,map_zero] at he

namespace Medium

variable (X : Medium a E)

lemma lift_vertex_gen (x : X.Plot n) :
    X.drawing.lift n (X.observations.vertices (Model.gen (M:=X.model) x)) =
      X.straighten.linear (Normalization.normalize X.model (Model.gen x)) := by
  rw [Observations.vertex_gen]
  change X.drawing.lift n (Bar.gen (List.ofFn x.vertices)) = _
  have e : Tuples.word (List.ofFn x.vertices) = Tuples.reindex x.vertices (Stairs.ordered n) := by
    rw [Stairs.ordered,Tuples.reindex_word,List.map_ofFn,Function.comp_id]
  rw [Drawing.lift_gen,e,← Stairs.section_natural,draw_reindex,Normalization.normalize_gen,
    Normalization.read,draw_target]
  apply congrArg (fun h => Placement.Linear.draw h _)
  funext k v
  rw [Model.Map.linear_red,X.straighten.pull]
  exact congrArg (Model.red (M:=X.model)) (X.affine_pull x.vertices v).symm

theorem lift_vertex {z : X.model.A} (hz : z ∈ X.model.block n) :
    X.drawing.lift n (X.observations.vertices z) =
      X.straighten.linear (Normalization.normalize X.model z) := by
  apply eq_of_span (f:=(X.drawing.lift n).comp X.observations.vertices)
    (g:=X.straighten.linear.comp (Normalization.normalize X.model)) _ hz
  rintro _ ⟨x,rfl⟩
  exact X.lift_vertex_gen x

def homotopy : X.model.A →+ X.model.A :=
  X.track.prism.comp (Normalization.normalize X.model) + Normalization.trace X.model

lemma homotopy_grade {z : X.model.A} (hz : z ∈ X.model.block n) :
    X.homotopy z ∈ X.model.grade (n+1) :=
  AddSubgroup.add_mem _ (X.track.prism_grade (X.model.grade_le _
    (Normalization.normalize_grade hz))) (Normalization.trace_grade hz)

theorem homotopy_boundary {z : X.model.A} (hz : z ∈ X.model.grade (n+1)) :
    X.model.d (X.homotopy z) + X.homotopy (X.model.d z) =
      X.drawing.lift (n+1) (X.observations.vertices z) - z := by
  have h := X.model.grade_le _ hz
  rw [X.lift_vertex h,homotopy,AddMonoidHom.add_apply,AddMonoidHom.add_apply,
    AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,map_add,← Normalization.normalize_d h,
    add_add_add_comm,← X.track.prism_boundary (Normalization.normalize_grade h),
    Normalization.trace_boundary hz,sub_add_sub_cancel]

variable {X} {φ : X.val →* H}

theorem prism_respects (h : X.Respects φ) {z : X.model.A}
    (e : (X.observations.project φ).linear z = 0) :
    (X.observations.project φ).linear (X.track.prism z) = 0 := by
  apply descend_zero _ ((X.observations.project φ).linear.comp X.track.prism) _ e
  intro k x y he
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Track.prism_gen,Track.prism_gen,
    Track.put,Track.put,draw_target,draw_target]
  apply congrArg (fun a => Placement.Linear.draw a _)
  funext m v
  rw [Model.Map.linear_red,Model.Map.linear_red]
  exact congrArg Model.red (sweep_respects h he v)

theorem homotopy_respects (h : X.Respects φ) {z : X.model.A}
    (e : (X.observations.project φ).linear z = 0) :
    (X.observations.project φ).linear (X.homotopy z) = 0 := by
  have hn : (X.observations.project φ).linear (Normalization.normalize X.model z) = 0 := by
    rw [Normalization.normalize,Normalization.words_natural,e,map_zero]
  rw [homotopy,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,map_add,prism_respects h hn,
    zero_add,Normalization.trace,Normalization.words_natural,e,map_zero]

end Medium
end HaefligerThurston.ThinArray.Slit
