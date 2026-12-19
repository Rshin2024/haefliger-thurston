import AffinePlotSectionHom
import AffinePlotTuples

/-!
# Lifting normalized bar chains to integral smooth plot chains

Normalize at the last vertex and interpolate. The raw chain section
ensures the resulting linear map kills every degenerate bar tuple.
The common right action disappears under last-vertex normalization.
-/

noncomputable section
namespace HaefligerThurston.AffinePlot.Stairs
open Rapid Refinement Refinement.Tuples Finsupp

variable {G : Type} [Group G] {n p m : ℕ}

def orient (v : Fin (n+1) → G) := fun i => v i * (v (Fin.last n))⁻¹

lemma orient_last (v : Fin (n+1) → G) : orient v (Fin.last n) = 1 := mul_inv_cancel _

lemma orient_fixed {v : Fin (n+1) → G} (h : v (Fin.last n) = 1) : orient v = v := by
  funext i
  rw [orient,h,inv_one,mul_one]

lemma orient_translate (v : Fin (n+1) → G) (g : G) :
    orient ((fun x => x*g) ∘ v) = orient v := by
  funext i
  simp only [orient,Function.comp_apply,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]

lemma orient_ratio (v : Fin (n+1) → G) (i j : Fin (n+1)) :
    orient v i * (orient v j)⁻¹ = v i * (v j)⁻¹ := by
  rw [orient,orient,mul_inv_rev,inv_inv,← mul_assoc,inv_mul_cancel_right]

lemma orient_comp (v : Fin (n+1) → G) (u : Fin (m+1) → Fin (n+1)) :
    orient (orient v ∘ u) = orient (v ∘ u) := by
  exact orient_translate (v ∘ u) (v (Fin.last n))⁻¹

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def rawModel (v : Fin (n+1) → Diff E) := atom (affine (orient v))

def liftRaw (n : ℕ) : Raw (Diff E) →+ Chain E n :=
  (render rawModel).comp (sectionRaw _ (n+1))

lemma liftRaw_removed : removed (Diff E) ≤ (liftRaw (E:=E) n).ker := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ (rfl|h)
  · apply AddMonoidHom.mem_ker.mpr
    rw [liftRaw,AddMonoidHom.comp_apply,section_nil,render_zero _ (by simp)]
  · apply AddMonoidHom.mem_ker.mpr
    rw [liftRaw,AddMonoidHom.comp_apply,section_degenerate _ h,map_zero]

lemma liftRaw_translate (g : Diff E) (z : Raw (Diff E)) :
    liftRaw n (reindex (fun t => t*g) z) = liftRaw n z := by
  rw [liftRaw,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,← section_natural,render_map]
  simp only [rawModel,orient_translate]
  rfl

def liftNormal (n : ℕ) : Normal (Diff E) →+ Chain E n :=
  QuotientAddGroup.lift _ (liftRaw n) liftRaw_removed

lemma liftNormal_relations : (translations (Diff E)).relations ≤ (liftNormal (E:=E) n).ker := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨g,z,rfl⟩
  obtain ⟨w,rfl⟩ := Tuples.representative z
  apply AddMonoidHom.mem_ker.mpr
  rw [map_sub,sub_eq_zero]
  exact liftRaw_translate g w

def liftBar (n : ℕ) : Bar (Diff E) →+ Chain E n :=
  QuotientAddGroup.lift _ (liftNormal n) liftNormal_relations

lemma liftBar_bar (v : Fin (n+1) → Diff E) :
    liftBar n (bar v) = render rawModel (reindex v (sectionRaw _ (n+1) (ordered n))) := by
  change render rawModel (sectionRaw _ _ (word (List.ofFn v))) = _
  rw [section_natural,ordered,reindex_word,List.map_ofFn,Function.comp_id]

def Close (v : Fin (n+1) → Diff E) :=
  ∀ i j, gauge (v i * (v j)⁻¹) 1 ≤ 1/4

omit [FiniteDimensional ℝ E] in
lemma Close.comp {v : Fin (n+1) → Diff E} (h : Close v) (u : Fin (m+1) → Fin (n+1)) :
    Close (v ∘ u) := fun _ _ => h _ _

omit [FiniteDimensional ℝ E] in
lemma Close.small {v : Fin (n+1) → Diff E} (h : Close v) : SmallVertices (orient v) :=
  fun i => h i _

lemma affine_restrict {v : Fin (n+1) → Diff E} (h : Close v) (u : Fin (m+1) → Fin (n+1)) :
    (affine (orient v)).pull (corner ∘ u) = affine (orient (v ∘ u)) := by
  apply Plot.ext_smul
  intro t x
  rw [Plot.pull_apply,mul_smul,Function.comp_apply,affine_corner h.small (orient_last _),
    affine_action h.small (orient_last _),mix_bary,
    affine_action (h.comp u).small (orient_last _)]
  apply congrArg (fun z : Fin (m+1) → E => mix z t.val)
  funext j
  rw [Function.comp_apply,mix_corner,← mul_smul,orient_ratio]
  rfl

lemma lift_close {v : Fin (n+1) → Diff E} (h : Close v) :
    liftBar n (bar v) = normalizePlots n (atom (affine (orient v))) := by
  have e : standard n = reindex corner (ordered n) := by
    rw [ordered,reindex_word,List.map_ofFn,Function.comp_id]
    rfl
  rw [liftBar_bar,normalizePlots_atom,e,← section_natural,draw,render_map,render_map]
  simp only [rawModel,affine_restrict h]

omit [FiniteDimensional ℝ E] in
lemma normalizePlots_boundary (v : Chain E (n+1)) :
    differential n (normalizePlots (n+1) v) = normalizePlots n (differential n v) := by
  apply on_support ((differential n).comp (normalizePlots (n+1)))
    ((normalizePlots n).comp (differential n)) v
  intro σ _
  change differential n (normalizePlots _ (atom σ)) = normalizePlots _ (differential _ (atom σ))
  rw [normalizePlots_atom,draw_boundary,section_boundary,standard_boundary,differential_atom]
  simp only [map_sum,map_zsmul,← section_natural,draw_pull,Plot.face,normalizePlots_atom]

lemma lift_boundary {v : Fin (n+2) → Diff E} (h : Close v) :
    differential n (liftBar (n+1) (bar v)) = liftBar n (barBoundary (bar v)) := by
  rw [lift_close h,normalizePlots_boundary,differential_atom,bar_boundary,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,map_zsmul,Plot.face]
  change _ • normalizePlots _ (atom ((affine (orient v)).pull (corner ∘ i.succAbove))) =
    _ • liftBar _ (bar (v ∘ i.succAbove))
  rw [affine_restrict h,lift_close (h.comp i.succAbove)]

end HaefligerThurston.AffinePlot.Stairs
