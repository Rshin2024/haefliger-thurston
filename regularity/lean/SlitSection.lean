import SlitRead

/-!
# An integral section from normalized homogeneous bar chains

The section on raw tuple words precedes affine interpolation. Its
generic naturality statement also applies to quotient labels, where
only the images on individual simplices have to be chosen.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open AffinePlot Placement.Linear Refinement Tail
open AffinePlot.Stairs (sectionRaw section_natural section_nil section_degenerate
  section_grade section_boundary section_q)

variable {I E G H V W : Type} [Group G] [Group H] [AddCommGroup V] [AddCommGroup W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {a : Weight I} {n : ℕ}

structure Drawing (G V : Type) [Group G] [AddCommGroup V] where
  label : Labelled G V
  right : ∀ n (x : Fin (n+1) → G) (g : G), label n (fun j => x j*g) = label n x

namespace Drawing

variable (L : Drawing G V)

lemma draw_right (g : G) (z : Tuples.Raw G) :
    Placement.Linear.draw L.label (Tuples.reindex (fun t => t*g) z) =
      Placement.Linear.draw L.label z := by
  rw [draw_reindex]
  exact congrArg (fun h => Placement.Linear.draw h z) (funext fun _ => funext fun v => L.right _ v g)

def lift (n : ℕ) : Bar G →+ V :=
  Bar.lift (fun l => Placement.Linear.draw L.label (sectionRaw _ (n+1) (Tuples.word l)))
    (by rw [section_nil,draw_empty])
    (fun _ h => by rw [section_degenerate _ (Tuples.degenerate_word h),map_zero])
    (fun _ g => by rw [← Tuples.reindex_word,← section_natural,L.draw_right])

lemma lift_gen (n : ℕ) (l : List G) :
    L.lift n (Bar.gen l) = Placement.Linear.draw L.label (sectionRaw _ (n+1) (Tuples.word l)) :=
  Bar.lift_gen _ _ _ _ _

lemma lift_raw (n : ℕ) (z : Tuples.Raw G) :
    L.lift n (Bar.raw _ z) = Placement.Linear.draw L.label (sectionRaw _ (n+1) z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | of l => exact L.lift_gen _ _

lemma natural (K : Drawing H W) (φ : G →* H) (f : V →+ W)
    (h : ∀ k (v : Fin (k+1) → G), K.label k (φ ∘ v) = f (L.label k v))
    (n : ℕ) (z : Bar G) : K.lift n (Bar.push φ z) = f (L.lift n z) := by
  obtain ⟨u,rfl⟩ := Bar.raw_surj _ z
  rw [Bar.push_raw,lift_raw,lift_raw,← section_natural,draw_reindex,draw_target]
  exact congrArg (fun h => Placement.Linear.draw h _) (funext fun _ => funext fun v => h _ v)

end Drawing

namespace Medium

variable (X : Medium a E)

def drawing : Drawing X.val X.model.A where
  label _ v := Model.red (M:=X.model) (X.affine v)
  right _ v g := congrArg (Model.red (M:=X.model)) (X.affine_translate v g)

lemma draw_affine (u : Tuples.Raw X.val) :
    X.model.d (Placement.Linear.draw X.drawing.label u) =
      Placement.Linear.draw X.drawing.label (Tuples.boundary _ u) := by
  apply Placement.Linear.draw_boundary _ _ _ _ u
  · exact fun _ => Model.d_bottom (X.model.grade_le _ (Model.red_mem _))
  intro n v
  change X.model.d (Model.red (M:=X.model) (X.affine v)) = _
  rw [Model.d_red]
  exact Finset.sum_congr rfl (fun j _ => congrArg (fun y => (-1:ℤ)^j.val •
    Model.red (M:=X.model) y) (X.affine_pull v j.succAbove))

lemma lift_boundary (n : ℕ) (z : Bar X.val) :
    X.model.d (X.drawing.lift (n+1) z) = X.drawing.lift n (Bar.diff _ z) := by
  obtain ⟨u,rfl⟩ := Bar.raw_surj _ z
  rw [Drawing.lift_raw,ThinArray.diff_raw,Drawing.lift_raw,draw_affine,section_boundary]

lemma lift_grade {z : Bar X.val} (hz : z ∈ Bar.grade X.val n) :
    X.drawing.lift n z ∈ X.model.grade n := by
  apply map_of_span _ hz
  rintro _ ⟨l,hl,rfl⟩
  rw [Drawing.lift_gen]
  exact draw_span X.drawing.label (fun v => Model.red_mem (M:=X.model) (X.affine v))
    (section_grade l _ hl)

lemma vertex_draw {u : Tuples.Raw X.val} (hu : u ∈ level X.val (n+1)) :
    X.observations.vertices (Placement.Linear.draw X.drawing.label u) = Bar.raw _ u := by
  apply eq_of_span (f:=X.observations.vertices.comp (Placement.Linear.draw X.drawing.label))
    (g:=Bar.raw _) _ hu
  rintro _ ⟨l,hl,rfl⟩
  obtain ⟨v,rfl⟩ := Stairs.vector_of_length l hl
  rw [AddMonoidHom.comp_apply,draw_vector,Bar.raw_word]
  change X.observations.vertices (Model.red (M:=X.model) (X.affine v)) = _
  rw [Observations.vertex_red,affine_vertices]
  exact Stairs.bar_translate v _

theorem vertex_lift {z : Bar X.val} (hz : z ∈ Bar.grade X.val (n+1)) :
    X.observations.vertices (X.drawing.lift (n+1) z) = z := by
  apply eq_of_span (f:=X.observations.vertices.comp (X.drawing.lift (n+1)))
    (g:=AddMonoidHom.id _) _ hz
  rintro _ ⟨l,hl,rfl⟩
  rw [AddMonoidHom.comp_apply,Drawing.lift_gen,vertex_draw _ (section_grade _ _ hl)]
  exact congrArg (Bar.proj _) (section_q hl.le)

end Medium
end HaefligerThurston.ThinArray.Slit
