import FiniteSlotSmall
import GridPrismWidth
import GridActual

/-!
# Euclidean parameter graphs of the binary grid

Use the finite trees from the same arbitrary-weight grid as in the
cut resolution. Their barycentric coordinates are smooth and constant
outside a compact ball whenever the selectors are compactly supported.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Trees
open Rapid Filter Set Metric Topology Diagram Diagram.Grid
open AffinePlot (Param Point domain bary corner mix mix_apply)
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n m k : ℕ}

abbrev Position (E : Type) (n : ℕ) := Parameter E (Fin (n+1))

def Good (w : Weight E) :=
  ContDiff ℝ ∞ (fun z => (w z).val) ∧ ∃ R : ℝ, ∀ z, R < ‖z‖ → (w z).val = 0

def simplex (v : Bary (Fin (n+1))) : Point n := v.asPoint

def field (v : Position E n) := fun z => (simplex (v z)).val

def Graphical (v : Position E n) :=
  ContDiff ℝ ∞ (field v) ∧ ∃ (t : Point n) (R : ℝ), ∀ z, R < ‖z‖ → simplex (v z) = t

lemma corner_eq (j : Fin (n+1)) : simplex (Bary.atPoint j) = corner j := by
  apply Subtype.ext
  funext l
  change (if j=l then (1:ℝ) else 0) = (Pi.single j (1:ℝ) : Param n) l
  simp only [Pi.single_apply,eq_comm]

lemma coordinate_map (f : Fin (k+1) → Fin (n+1)) (u : Bary (Fin (k+1))) :
    simplex (u.map f) = bary (corner ∘ f) (simplex u) := by
  apply Subtype.ext
  funext j
  rw [AffinePlot.bary_at]
  change u.eval (fun l => if f l = j then 1 else 0) =
    ∑ l, u.mass l * (Pi.single (f l) (1:ℝ) : Param n) j
  rw [← u.mass_eval]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.single_apply,eq_comm]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma field_blend (w : Weight E) (u v : Position E n) :
    field (blend w (u,v)) =
      fun z => (w z).val • field v z + (1-(w z).val) • field u z := by
  funext z j
  exact Bary.mix_eval _ _ _ _

lemma graphical_const (j : Fin (n+1)) : Graphical (constant E j) :=
  ⟨by unfold field constant;exact contDiff_const,corner j,0,fun _ _ => corner_eq j⟩

lemma graphical {a : List (Weight E)} (h : ∀ w ∈ a, Good w) {v : Position E n}
    (hv : v ∈ trees _ a) : Graphical v := by
  induction a generalizing v with
  | nil =>
    obtain ⟨j,rfl⟩ := hv
    exact graphical_const _
  | cons w a ih =>
    rcases hv with ⟨j,rfl⟩|⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    · exact graphical_const _
    have hg := @ih (fun _ he => h _ (List.mem_cons_of_mem _ he))
    obtain ⟨du,t,R,e⟩ := hg hu
    obtain ⟨dw,r,hw⟩ := h w (List.mem_cons_self ..)
    refine ⟨?_,t,max r R,?_⟩
    · rw [field_blend]
      exact (dw.smul (hg hv).1).add ((contDiff_const.sub dw).smul du)
    intro z hz
    rw [blend,Bary.left (hw z ((le_max_left ..).trans_lt hz))]
    exact e z ((le_max_right ..).trans_lt hz)

def parameter (v : Fin (m+1) → Position E k) (t : Point m) (z : E) : Point k :=
  bary (fun j => simplex (v j z)) t

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma parameter_pull (v : Fin (m+1) → Position E k) (f : Fin (n+1) → Fin (m+1))
    (t : Point n) (z : E) :
    parameter (v ∘ f) t z = parameter v (bary (corner ∘ f) t) z := by
  simp only [parameter,AffinePlot.bary_comp,Function.comp_def,AffinePlot.bary_corner]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma parameter_change (v : Fin (m+1) → Position E k) (f : Fin (k+1) → Fin (n+1))
    (t : Point m) (z : E) :
    parameter (change E f ∘ v) t z = bary (corner ∘ f) (parameter v t z) := by
  simp only [parameter,change,Function.comp_def,coordinate_map,AffinePlot.bary_comp]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma parameter_const (v : Fin (m+1) → Fin (n+1)) (t : Point m) (z : E) :
    parameter (constant E ∘ v) t z = bary (corner ∘ v) t := by
  simp only [parameter,constant,Function.comp_def,corner_eq]

end HaefligerThurston.FiniteSlot.Trees
