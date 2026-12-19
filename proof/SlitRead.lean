import SlitNormalize

/-!
# Vertex evaluation on integral chains of observations
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.Observations
open AffinePlot Placement.Linear Refinement Tail

variable {I G H : Type} [Group G] [Group H] {n : ℕ} (X : Observations I G)

def vertices : X.model.A →+ Bar G := Model.extend (fun _ x => Stairs.bar x.vertices)

lemma vertex_gen (x : X.Label n) : X.vertices (Model.gen (M:=X.model) x) =
    Stairs.bar x.vertices := by rw [vertices,Model.extend_gen]

lemma vertex_base (n : ℕ) :
    X.vertices (Model.gen (X.model.base (n+1))) = 0 := by
  rw [vertex_gen]
  change Stairs.bar (fun _ : Fin (n+2) => (1:G)) = 0
  apply Stairs.bar_degenerate
  rw [List.ofFn_succ,List.ofFn_succ]
  exact .repeated _ _

lemma vertex_red (x : X.Label (n+1)) :
    X.vertices (Model.red (M:=X.model) x) = Stairs.bar x.vertices := by
  rw [Model.red,map_sub,vertex_gen,vertex_base,sub_zero]

lemma vertex_restriction (x : X.Label n) {m : ℕ} (v : Fin (m+1) → Fin (n+1)) :
    X.vertices (Model.gen (X.model.pull x v)) = Stairs.bar (x.vertices ∘ v) := by
  rw [vertex_gen]
  change Stairs.bar (x.restrict (corner ∘ v)).vertices = _
  rw [Label.vertices_restrict]
  exact Stairs.bar_translate _ _

lemma vertex_diff_gen (x : X.Label n) :
    Bar.diff _ (X.vertices (Model.gen (M:=X.model) x)) =
      X.vertices (X.model.d (Model.gen (M:=X.model) x)) := by
  cases n with
  | zero =>
    rw [Model.d_vertex,map_zero,vertex_gen]
    exact Bar.diff_zero_grade (Bar.gen_grade List.length_ofFn)
  | succ n =>
    rw [vertex_gen,Model.d_succ,map_sum]
    change Stairs.barBoundary (Stairs.bar x.vertices) = _
    rw [Stairs.bar_boundary]
    exact Finset.sum_congr rfl (fun i _ => by rw [map_zsmul,vertex_restriction];rfl)

lemma vertex_diff (z : X.model.A) :
    Bar.diff _ (X.vertices z) = X.vertices (X.model.d z) :=
  Model.on_gen (f:=(Bar.diff _).comp X.vertices) (g:=X.vertices.comp X.model.d) z
    (fun _ x => X.vertex_diff_gen x)

lemma vertex_grade {z : X.model.A} (hz : z ∈ X.model.grade n) :
    X.vertices z ∈ Bar.grade G n ⊓ Bar.reduced G := by
  cases n with
  | zero =>
    rw [Model.grade_zero,AddSubgroup.mem_bot] at hz
    rw [hz,map_zero]
    exact AddSubgroup.zero_mem _
  | succ n =>
    apply map_of_span _ hz
    rintro _ ⟨x,rfl⟩
    rw [vertex_red]
    have h : Stairs.bar x.vertices ∈ Bar.grade G (n+1) :=
      Bar.gen_grade List.length_ofFn
    exact ⟨h,Bar.positive_reduced h⟩

def evaluate : Assembly.ChainMap X.model.complex (tailComplex G) where
  f := X.vertices
  grade _ _ h := X.vertex_grade h
  commute _ z _ := X.vertex_diff z

lemma vertex_project (φ : G →* H) (z : X.model.A) :
    (unconstrained I H).vertices ((X.project φ).linear z) = Bar.push φ (X.vertices z) := by
  apply Model.on_gen (f:=(unconstrained I H).vertices.comp (X.project φ).linear)
    (g:=(Bar.push φ).comp X.vertices)
  intro k x
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Model.Map.linear_gen,vertex_gen,vertex_gen]
  change Bar.gen (List.ofFn ((X.project φ).f x).vertices) = Bar.push φ
    (Bar.gen (List.ofFn x.vertices))
  rw [Bar.push_gen,List.map_ofFn]
  rfl

end HaefligerThurston.ThinArray.Slit.Observations
