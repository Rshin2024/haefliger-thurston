import FiniteDirect.AffinePlotDyadic

/-!
# A chain homotopy for any number of staircase subdivisions

Cone the remaining defect from the first vertex of the original tuple.
The number of subdivisions is independent of the recursion depth.
-/
noncomputable section
namespace FiniteOrderTools.AffinePlot.Stairs
open Refinement Refinement.Tuples

variable {m n : ℕ}

def changed (k : ℕ) (H : Raw (Point n) →+ Raw (Point n)) :
    Raw (Point n) →+ Raw (Point n) :=
  mesh n k - AddMonoidHom.id _ - H.comp (boundary _)

lemma changed_val (k : ℕ) (H : Raw (Point n) →+ Raw (Point n)) (z) :
    changed k H z = mesh n k z - z - H (boundary _ z) := rfl

def coneWord (k : ℕ) (H : Raw (Point n) →+ Raw (Point n)) :
    List (Point n) → Raw (Point n)
  | [] => 0
  | x::xs => prepend x (changed k H (word (x::xs)))

def hom (n k : ℕ) : ℕ → Raw (Point n) →+ Raw (Point n)
  | 0 => 0
  | a+1 => FreeAbelianGroup.lift (coneWord k (hom n k a))

@[simp] lemma hom_zero (k : ℕ) (z : Raw (Point n)) : hom n k 0 z = 0 := rfl

lemma hom_nil (k a : ℕ) : hom n k a (word []) = 0 := by
  cases a with
  | zero => rfl
  | succ a => exact (FreeAbelianGroup.lift_apply_of _ _).trans rfl

lemma hom_cons (k a : ℕ) (x : Point n) (xs : List (Point n)) :
    hom n k (a+1) (word (x::xs)) = prepend x (changed k (hom n k a) (word (x::xs))) :=
  FreeAbelianGroup.lift_apply_of (coneWord k (hom n k a)) (x::xs)

lemma hom_affine (v : Fin (m+1) → Point n) (k a : ℕ) (z : Raw (Point m)) :
    reindex (bary v) (hom m k a z) = hom n k a (reindex (bary v) z) := by
  induction a generalizing z with
  | zero => simp
  | succ a ih =>
    induction z using FreeAbelianGroup.induction_on with
    | zero => simp
    | neg _ e => simp only [map_neg,e]
    | add _ _ e f => simp only [map_add,e,f]
    | of l =>
      change reindex _ (hom _ k _ (word l)) = hom _ k _ (reindex _ (word l))
      cases l with
      | nil => rw [hom_nil,map_zero,reindex_word,List.map_nil,hom_nil]
      | cons x xs =>
        rw [hom_cons,reindex_prepend,changed_val,map_sub (reindex _),map_sub (reindex _),mesh_affine,ih,
          reindex_boundary,reindex_word,List.map_cons,hom_cons,changed_val]

def lengthAtMost (n a : ℕ) := words (fun l : List (Point n) => l.length ≤ a)

lemma faces_shorter (l : List (Point n)) {a : ℕ} (h : l.length ≤ a+1) :
    faces l ∈ lengthAtMost n a := by
  have le : words (Face l) ≤ lengthAtMost n a := by
    apply (AddSubgroup.closure_le _).mpr
    rintro z ⟨u,hu,rfl⟩
    exact word_mem (show u.length ≤ a by have := hu.length; omega)
  exact le (faces_words l)

lemma hom_formula (k a : ℕ) {z : Raw (Point n)} (hz : z ∈ lengthAtMost n (a+1)) :
    boundary _ (hom n k (a+1) z) = changed k (hom n k a) z := by
  induction a generalizing z with
  | zero =>
    apply eq_of_span (f := (boundary _).comp (hom n k 1)) (g := changed k (hom n k 0)) _ hz
    rintro _ ⟨l,hl,rfl⟩
    rw [AddMonoidHom.comp_apply]
    cases l with
    | nil => rw [hom_nil,map_zero,changed_val,mesh_nil,hom_zero,sub_self,sub_zero]
    | cons x xs =>
      have he : xs = [] := by simpa using hl
      subst xs
      rw [hom_cons,boundary_prepend,changed_val,map_sub (boundary _),map_sub (boundary _),mesh_boundary,
        boundary_word,faces_cons,faces_nil,map_zero,sub_zero,mesh_nil,hom_zero,map_zero,
        sub_self,sub_zero,sub_zero,map_zero,sub_zero]
  | succ a ih =>
    apply eq_of_span (f := (boundary _).comp (hom n k (a+2))) (g := changed k (hom n k (a+1))) _ hz
    rintro _ ⟨l,hl,rfl⟩
    rw [AddMonoidHom.comp_apply]
    cases l with
    | nil => rw [hom_nil,map_zero,changed_val,mesh_nil,sub_self,boundary_word,faces_nil,
        map_zero,sub_zero]
    | cons x xs =>
      have he := ih (faces_shorter (x::xs) hl)
      rw [hom_cons,boundary_prepend]
      have h₀ : boundary _ (changed k (hom n k (a+1)) (word (x::xs))) = 0 := by
        rw [changed_val,map_sub,map_sub,mesh_boundary,boundary_word,he,changed_val,
          boundary_faces,map_zero,sub_zero,sub_self]
      rw [h₀,map_zero,sub_zero]

theorem hom_boundary (k a : ℕ) {z : Raw (Point n)} (hz : z ∈ lengthAtMost n (a+1)) :
    boundary _ (hom n k (a+1) z) + hom n k a (boundary _ z) = mesh n k z - z := by
  rw [hom_formula k a hz,changed_val,sub_add_cancel]

end FiniteOrderTools.AffinePlot.Stairs
