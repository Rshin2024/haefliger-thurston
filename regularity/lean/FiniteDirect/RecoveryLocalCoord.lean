import FiniteDirect.Recovery

/-!
# Commuting retractions onto the incident facets

Choose a vertex whose barycentric coordinate is positive at the given
boundary point. To retract to any incident facet, transfer the weight
on its omitted vertex to the chosen vertex. The same vertex is used for
every retraction, so the retractions commute. The construction includes
the boundary of a one-simplex.
-/

noncomputable section
namespace FiniteDirect.Recovery.LocalPatch

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteTransport
open scoped Topology ContDiff

variable {k n : ℕ}

lemma face_val (i : Fin (k+2)) (a : Δ k) :
    (facePoint i a).val = stdSimplex.map i.succAbove a := rfl

lemma face_injective (i : Fin (k+2)) : Function.Injective (facePoint i) :=
  fun _ _ e => Hur.insert_injective i (congrArg Subtype.val e)

lemma face_cont (i : Fin (k+2)) : Continuous (facePoint i) :=
  (cover k).continuous.comp (continuous_const.prodMk continuous_id)

lemma has_face (x : Edge k) : ∃ i a, facePoint i a = x := by
  obtain ⟨⟨i,a⟩,h⟩ := (cover_quotient k).surjective x
  exact ⟨i,a,h⟩

/-- An anchor does not occur among the indices of the incident facets. -/
lemma anchor (x : Edge k) :
    ∃ l : Fin (k+2), ∀ (i : Fin (k+2)) (a : Δ k), facePoint i a = x → l ≠ i := by
  have h : ∃ l, x.val.val l ≠ 0 := by
    by_contra! hn
    have e := x.val.property.2
    rw [Finset.sum_eq_zero (fun i _ => hn i)] at e
    exact zero_ne_one e
  obtain ⟨l,hl⟩ := h
  refine ⟨l,fun i a e hli => hl ?_⟩
  rw [← e,hli]
  exact Hur.insert_zero i a

/-- The branch at l = i is never used for an incident facet. -/
def dropIndex (l i j : Fin (k+2)) : Fin (k+1) :=
  if h : j ≠ i then (Fin.exists_succAbove_eq h).choose
  else if h : l ≠ i then (Fin.exists_succAbove_eq h).choose else 0

lemma drop_right (l i : Fin (k+2)) :
    dropIndex l i ∘ i.succAbove = id := by
  funext j
  apply Fin.succAbove_right_injective (p := i)
  simp only [Function.comp_apply, dropIndex, dite_eq_left (Fin.succAbove_ne i j), id_eq]
  exact (Fin.exists_succAbove_eq (Fin.succAbove_ne i j)).choose_spec

def move (l i j : Fin (k+2)) := if j = i then l else j

lemma drop_left {l i : Fin (k+2)} (h : l ≠ i) :
    i.succAbove ∘ dropIndex l i = move l i := by
  funext j
  by_cases hji : j = i
  · subst j
    simp only [Function.comp_apply,dropIndex,dite_eq_right (not_not.mpr rfl),
      dite_eq_left h, move, ite_true]
    exact (Fin.exists_succAbove_eq h).choose_spec
  · simp only [Function.comp_apply,dropIndex,dite_eq_left hji,move,ite_eq_right hji]
    exact (Fin.exists_succAbove_eq hji).choose_spec

lemma move_commute {l i j : Fin (k+2)} (hi : l ≠ i) (hj : l ≠ j) :
    move l i ∘ move l j = move l j ∘ move l i := by
  by_cases e : i = j
  · rw [e]
  funext p
  by_cases ep : p = i
  · simp [Function.comp_apply, move, ep, e, hj]
  by_cases eq : p = j
  · simp [Function.comp_apply, move, eq, Ne.symm e, hi]
  simp [Function.comp_apply, move, ep, eq]

/-- Barycentric coordinates in the target facet. -/
def parameter (l i : Fin (k+2)) (x : Edge k) : Δ k :=
  stdSimplex.map (dropIndex l i) x.val

/-- The corresponding boundary point. -/
def project (l i : Fin (k+2)) (x : Edge k) : Edge k :=
  facePoint i (parameter l i x)

lemma parameter_cont (l i : Fin (k+2)) : Continuous (parameter l i) :=
  (stdSimplex.continuous_map _).comp continuous_subtype_val

lemma project_cont (l i : Fin (k+2)) : Continuous (project l i) :=
  (face_cont i).comp (parameter_cont l i)

lemma parameter_face (l i : Fin (k+2)) (a : Δ k) :
    parameter l i (facePoint i a) = a := by
  rw [parameter, face_val, stdSimplex.map_comp_apply, drop_right, stdSimplex.map_id_apply]

lemma project_face (l i : Fin (k+2)) (a : Δ k) :
    project l i (facePoint i a) = facePoint i a := by rw [project, parameter_face]

lemma project_val {l i : Fin (k+2)} (h : l ≠ i) (x : Edge k) :
    (project l i x).val = stdSimplex.map (move l i) x.val := by
  rw [project,face_val,parameter,stdSimplex.map_comp_apply,drop_left h]

lemma project_commute {l i j : Fin (k+2)} (hi : l ≠ i) (hj : l ≠ j) (x : Edge k) :
    project l i (project l j x) = project l j (project l i x) := by
  apply Subtype.ext
  rw [project_val hi,project_val hj,project_val hj,project_val hi,
    stdSimplex.map_comp_apply,stdSimplex.map_comp_apply,move_commute hi hj]

/-- Retraction to i preserves every other incident facet j. -/
lemma projected_face {l i j : Fin (k+2)} (hi : l ≠ i) (hj : l ≠ j) (a : Δ k) :
    facePoint i (parameter l i (facePoint j a)) =
      facePoint j (parameter l j (project l i (facePoint j a))) := by
  have he := project_commute hi hj (facePoint j a)
  rw [project_face] at he
  exact he

lemma ambient_regular {m : ℕ} (v : Fin (m+1) → Fin (k+1)) [FiniteDirect.Regularity] :
    ContDiff ℝ FiniteDirect.order (FiniteAtlasTools.ambient (n := n) v) :=
  ((FunOnFinite.linearMap ℝ ℝ v).toContinuousLinearMap.contDiff.comp
    contDiff_fst).prodMk contDiff_snd

lemma ambient_parameter (l i : Fin (k+2)) (x : Edge k) (z : Model n) :
    FiniteAtlasTools.ambient (dropIndex l i) (x.val.val,z) =
      ((parameter l i x).val,z) := rfl

lemma ambient_face (i : Fin (k+2)) (a : Δ k) (z : Model n) :
    FiniteAtlasTools.ambient i.succAbove (a.val,z) = ((facePoint i a).val.val,z) := rfl

end FiniteDirect.Recovery.LocalPatch
