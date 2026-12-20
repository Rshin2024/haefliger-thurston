import AffinePlotSection
import AffinePlotStairChain

/-!
# Lifting normalized plot chains without changing homology

The normalized tuple section is natural on parameter tuples. Coning
its defect inside the original parameter simplex gives a homotopy
before any degeneracy quotient is taken.
-/

noncomputable section
namespace HaefligerThurston.AffinePlot.Stairs
open Refinement Refinement.Tuples Finsupp

variable {X Y : Type} {n : ℕ}

def delta (n : ℕ) (H : Raw X →+ Raw X) :=
  sectionRaw X (n+1) - AddMonoidHom.id _ - H.comp (boundary _)

lemma delta_apply (n : ℕ) (H : Raw X →+ Raw X) (z : Raw X) :
    delta n H z = sectionRaw X (n+1) z - z - H (boundary _ z) := rfl

def liftCone (n : ℕ) (H : Raw X →+ Raw X) : List X → Raw X
  | [] => 0
  | x::xs => prepend x (delta n H (word (x::xs)))

def retract (X : Type) : ℕ → Raw X →+ Raw X
  | 0 => 0
  | n+1 => FreeAbelianGroup.lift (liftCone n (retract X n))

lemma retract_nil (n : ℕ) : retract X n (word []) = 0 := by
  cases n with
  | zero => rfl
  | succ n => exact FreeAbelianGroup.lift_apply_of (liftCone n (retract X n)) []

lemma retract_cons (n : ℕ) (x : X) (xs : List X) :
    retract X (n+1) (word (x::xs)) = prepend x (delta n (retract X n) (word (x::xs))) :=
  FreeAbelianGroup.lift_apply_of (liftCone n (retract X n)) (x::xs)

lemma retract_natural (f : X → Y) (n : ℕ) (z : Raw X) :
    reindex f (retract X n z) = retract Y n (reindex f z) := by
  induction n generalizing z with
  | zero => simp [retract]
  | succ n ih =>
    induction z using FreeAbelianGroup.induction_on with
    | zero => simp
    | neg _ e => simp only [map_neg,e]
    | add _ _ e h => simp only [map_add,e,h]
    | of l =>
      change reindex _ (retract _ _ (word l)) = retract _ _ (reindex _ (word l))
      cases l with
      | nil => rw [retract_nil,map_zero,reindex_word,List.map_nil,retract_nil]
      | cons x xs =>
        rw [retract_cons,reindex_prepend,delta_apply,map_sub (reindex _),map_sub (reindex _),
          section_natural,ih,reindex_boundary,reindex_word,List.map_cons,retract_cons,delta_apply]

lemma retract_boundary (n : ℕ) (l : List X) (hl : l.length ≤ n+1) :
    boundary _ (retract X (n+1) (word l)) = delta n (retract X n) (word l) := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => simp [retract_nil,delta_apply,section_nil]
    | cons x xs =>
      have e : xs = [] := by simpa using hl
      subst xs
      rw [retract_cons,boundary_prepend]
      have h : boundary _ (delta 0 (retract X 0) (word [x])) = 0 := by
        rw [delta_apply,map_sub,map_sub,section_boundary,boundary_word,faces_cons,faces_nil,
          map_zero,sub_zero,section_nil,retract_nil,map_zero,sub_self,sub_zero]
      rw [h,map_zero,sub_zero]
  | succ n ih =>
    cases l with
    | nil => simp [retract_nil,delta_apply,section_nil]
    | cons x xs =>
      have e : boundary _ (retract X (n+1) (faces (x::xs))) =
          delta n (retract X n) (faces (x::xs)) := by
        apply eq_of_span (f:=(boundary _).comp (retract X (n+1))) (g:=delta n (retract X n))
          _ (faces_words (x::xs))
        rintro _ ⟨l,h,rfl⟩
        exact ih l (by have := h.length; omega)
      rw [retract_cons,boundary_prepend]
      have h : boundary _ (delta (n+1) (retract X (n+1)) (word (x::xs))) = 0 := by
        rw [delta_apply,map_sub,map_sub,section_boundary,boundary_word,e,delta_apply,
          boundary_faces,map_zero,sub_zero,sub_self]
      rw [h,map_zero,sub_zero]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def normalizePlots (n : ℕ) : Chain E n →ₗ[ℤ] Chain E n :=
  linearCombination ℤ (fun σ => draw σ n (sectionRaw _ (n+1) (standard n)))

def traceSection (n : ℕ) : Chain E n →ₗ[ℤ] Chain E (n+1) :=
  linearCombination ℤ (fun σ => draw σ (n+1) (retract _ (n+1) (standard n)))

lemma normalizePlots_atom (σ : Plot E n) :
    normalizePlots n (atom σ) = draw σ n (sectionRaw _ (n+1) (standard n)) := by
  rw [normalizePlots,atom,linearCombination_single,one_smul]

lemma traceSection_atom (σ : Plot E n) :
    traceSection n (atom σ) = draw σ (n+1) (retract _ (n+1) (standard n)) := by
  rw [traceSection,atom,linearCombination_single,one_smul]

lemma traceSection_boundary_atom (σ : Plot E (n+1)) :
    differential (n+1) (traceSection (n+1) (atom σ)) + traceSection n (differential n (atom σ)) =
      normalizePlots (n+1) (atom σ) - atom σ := by
  have e : boundary _ (retract _ (n+2) (standard (n+1))) =
      delta (n+1) (retract _ (n+1)) (standard (n+1)) :=
    retract_boundary _ _ List.length_ofFn.le
  rw [traceSection_atom,draw_boundary,e,delta_apply,map_sub,map_sub,draw_standard,
    normalizePlots_atom,sub_add_eq_add_sub,sub_eq_iff_eq_add,add_right_inj]
  rw [differential_atom,standard_boundary]
  simp only [map_sum,map_zsmul,← retract_natural,draw_pull,Plot.face,traceSection_atom]

theorem traceSection_boundary (v : Chain E (n+1)) :
    differential (n+1) (traceSection (n+1) v) + traceSection n (differential n v) =
      normalizePlots (n+1) v - v := by
  have e := on_support ((differential (n+1)).comp (traceSection (n+1)) +
    (traceSection n).comp (differential n)) (normalizePlots (n+1) - LinearMap.id) v
  simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply] at e
  exact e (fun σ _ => traceSection_boundary_atom σ)

end HaefligerThurston.AffinePlot.Stairs
