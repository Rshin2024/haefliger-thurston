import ThinPlotMask
import AffinePlotRecover

/-!
# Realization of a tail tuple as one actual simultaneous simplex

Choose representatives after normalizing in the tail group. The
choice is immaterial off a finite set, uniformly over the finitely
many vertices. The entire face identity holds as a smooth plot there.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Rapid Filter AffinePlot

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {a : Weight I} {n : ℕ}

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] in
private lemma rep_exists (g : tails a D P) : ∃ u : arrays a D P,
    ThinArray.project a u = g ∧ (g = 1 → u = 1) := by
  by_cases h : g = 1
  · exact ⟨1,(map_one _).trans h.symm,fun _ => rfl⟩
  obtain ⟨u,hu⟩ := project_surjective a D P g
  exact ⟨u,hu,fun e => (h e).elim⟩

def rep (g : tails a D P) := (rep_exists g).choose

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] in
lemma rep_one : rep (1:tails a D P) = 1 := (rep_exists _).choose_spec.2 rfl

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] in
lemma rep_eq (g : tails a D P) : ThinArray.project a (rep g) = g :=
  (rep_exists _).choose_spec.1

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] in
lemma rep_ratio (g h : tails a D P) :
    (rep (g*h⁻¹)).val =ᶠ[cofinite] (rep g * (rep h)⁻¹).val := by
  apply project_eq.mp
  rw [map_mul,map_inv,rep_eq,rep_eq,rep_eq]

def rawVertices (v : Fin (n+1) → tails a D P) (i : I) (j : Fin (n+1)) := (rep (v j)).val i

def model (v : Fin (n+1) → tails a D P) : Simplex a D P n :=
  interpolate (fun j => rep (Stairs.orient v j)) (by rw [Stairs.orient_last,rep_one])

lemma model_at (v : Fin (n+1) → tails a D P) (i : I) :
    (model v).val i = affine (rawVertices (Stairs.orient v) i) := rfl

lemma model_translate (v : Fin (n+1) → tails a D P) (g : tails a D P) :
    model ((fun t => t*g) ∘ v) = model v := by
  apply Simplex.ext
  intro i
  rw [model_at,model_at,Stairs.orient_translate]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] in
lemma rep_vertices (v : Fin (n+1) → tails a D P) :
    ∀ᶠ i in cofinite, rawVertices (Stairs.orient v) i = Stairs.orient (rawVertices v i) := by
  have h := eventually_all.mpr (fun j => rep_ratio (v j) (v (Fin.last n)))
  filter_upwards [h] with i hi
  exact funext hi

lemma close_vertices (v : Fin (n+1) → tails a D P) :
    ∀ᶠ i in cofinite, Stairs.Close (rawVertices v i) :=
  eventually_all.mpr fun j => eventually_all.mpr fun k =>
    (eventually_small (rep (v j) * (rep (v k))⁻¹)).mono (fun _ e => small_le e)

lemma model_eq (v : Fin (n+1) → tails a D P) :
    (model v).val =ᶠ[cofinite] (fun i => affine (Stairs.orient (rawVertices v i))) := by
  filter_upwards [rep_vertices v] with i hi
  exact (model_at v i).trans (congrArg affine hi)

lemma model_face (v : Fin (n+2) → tails a D P) (j : Fin (n+2)) :
    ((model v).face j).val =ᶠ[cofinite] (model (v ∘ j.succAbove)).val := by
  filter_upwards [model_eq v,model_eq (v ∘ j.succAbove),close_vertices v] with i hi hj hk
  change ((model v).val i).face j = _
  rw [hi,hj,Plot.face]
  exact Stairs.affine_restrict hk j.succAbove

lemma vertices_model (v : Fin (n+1) → tails a D P) : vertices (model v) = Stairs.orient v := by
  funext j
  change ThinArray.project a ((model v).sample (corner j)) = _
  apply Eq.trans _ (rep_eq (Stairs.orient v j))
  apply project_eq.mpr
  filter_upwards [model_eq v,close_vertices v,rep_vertices v] with i hi hk he
  change ((model v).val i).val (corner j) = rawVertices (Stairs.orient v) i j
  rw [hi,he,affine_corner hk.small (Stairs.orient_last _)]

lemma read_model (v : Fin (n+1) → tails a D P) : read n (generator (model v)) = Stairs.bar v := by
  rw [read_generator,vertices_model]
  exact Stairs.bar_translate v (v (Fin.last n))⁻¹

end HaefligerThurston.ThinArray
