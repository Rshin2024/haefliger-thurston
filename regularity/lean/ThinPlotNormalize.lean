import ThinPlotSection

/-!
# Normalization and its homotopy on simultaneous arrays

The section on ordered vertex indices is applied before straightening.
Thus the partial normalization itself is an exact chain map on all
arrays, with a genuine homotopy preserving the joint estimates.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open AffinePlot Refinement Finsupp
open AffinePlot.Stairs (ordered ordered_boundary sectionRaw section_boundary section_natural
  retract retract_boundary retract_natural delta delta_apply)

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [ProperSpace D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P] {a : Weight I} {n m : ℕ}

def restrict (σ : Simplex a D P n) (v : Fin (m+1) → Fin (n+1)) :=
  σ.pull (corner ∘ v)

lemma restrict_comp (σ : Simplex a D P n) (v : Fin (m+1) → Fin (n+1))
    {k : ℕ} (u : Fin (k+1) → Fin (m+1)) :
    restrict (restrict σ v) u = restrict σ (v ∘ u) := by
  rw [restrict,restrict,restrict,Simplex.pull_comp]
  simp only [Function.comp_def,bary_corner]

lemma restrict_face (σ : Simplex a D P n) (v : Fin (m+2) → Fin (n+1)) (j : Fin (m+2)) :
    (restrict σ v).face j = restrict σ (v ∘ j.succAbove) :=
  restrict_comp σ v j.succAbove

def draw (σ : Simplex a D P n) (m : ℕ) : Tuples.Raw (Fin (n+1)) →+ Chains a D P m :=
  Stairs.render (fun v => generator (restrict σ v))

lemma draw_ordered (σ : Simplex a D P n) : draw σ n (ordered n) = generator σ := by
  rw [draw,ordered,Stairs.render_vector,restrict,Function.comp_id,Simplex.pull_id]

lemma draw_boundary (σ : Simplex a D P n) (m : ℕ) (z : Tuples.Raw (Fin (n+1))) :
    boundary m (draw σ (m+1) z) = draw σ m (Tuples.boundary _ z) := by
  apply Stairs.render_boundary (fun v => generator (restrict σ v))
    (fun v => generator (restrict σ v)) (boundary m).toAddMonoidHom _ z
  intro v
  simp only [LinearMap.toAddMonoidHom_coe,boundary_generator,restrict_face,Function.comp_def]

lemma draw_face (σ : Simplex a D P (n+1)) (j : Fin (n+2)) (m : ℕ) (z : Tuples.Raw (Fin (n+1))) :
    draw σ m (Tuples.reindex j.succAbove z) = draw (σ.face j) m z := by
  change _ = draw (restrict σ j.succAbove) m z
  rw [draw,draw,Stairs.render_map]
  simp only [restrict_comp]

def normalize (n : ℕ) : Chains a D P n →ₗ[ℤ] Chains a D P n :=
  linearCombination ℤ (fun σ => draw σ n (sectionRaw _ (n+1) (ordered n)))

def normTrace (n : ℕ) : Chains a D P n →ₗ[ℤ] Chains a D P (n+1) :=
  linearCombination ℤ (fun σ => draw σ (n+1) (retract _ (n+1) (ordered n)))

lemma normalize_gen (σ : Simplex a D P n) :
    normalize n (generator σ) = draw σ n (sectionRaw _ (n+1) (ordered n)) := by
  rw [normalize,generator,linearCombination_single,one_smul]

lemma normTrace_gen (σ : Simplex a D P n) :
    normTrace n (generator σ) = draw σ (n+1) (retract _ (n+1) (ordered n)) := by
  rw [normTrace,generator,linearCombination_single,one_smul]

lemma normalize_boundary (v : Chains a D P (n+1)) :
    boundary n (normalize (n+1) v) = normalize n (boundary n v) := by
  apply on_support ((boundary n).comp (normalize (n+1))) ((normalize n).comp (boundary n)) v
  intro σ _
  change boundary n (normalize _ (generator σ)) = normalize _ (boundary _ (generator σ))
  rw [normalize_gen,draw_boundary,section_boundary,ordered_boundary,boundary_generator]
  simp only [map_sum,map_zsmul,← section_natural,draw_face,normalize_gen]

lemma normTrace_formula (σ : Simplex a D P (n+1)) :
    boundary (n+1) (normTrace (n+1) (generator σ)) + normTrace n (boundary n (generator σ)) =
      normalize (n+1) (generator σ) - generator σ := by
  have e : Tuples.boundary _ (retract _ (n+2) (ordered (n+1))) =
      delta (n+1) (retract _ (n+1)) (ordered (n+1)) :=
    retract_boundary _ _ List.length_ofFn.le
  rw [normTrace_gen,draw_boundary,e,delta_apply,map_sub,map_sub,draw_ordered,
    normalize_gen,sub_add_eq_add_sub,sub_eq_iff_eq_add,add_right_inj,boundary_generator,ordered_boundary]
  simp only [map_sum,map_zsmul,← retract_natural,draw_face,normTrace_gen]

theorem normTrace_boundary (v : Chains a D P (n+1)) :
    boundary (n+1) (normTrace (n+1) v) + normTrace n (boundary n v) =
      normalize (n+1) v - v := by
  have e := on_support ((boundary (n+1)).comp (normTrace (n+1)) +
    (normTrace n).comp (boundary n)) (normalize (n+1) - LinearMap.id) v
  simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply] at e
  exact e (fun σ _ => normTrace_formula σ)

end HaefligerThurston.ThinArray
