import ThinPlotCore

/-!
# The thin array simplicial set

Order preserving maps act through the actual pullbacks of smooth
plots. Restriction to a set of slots extends by the constant plot.
Any one ordinary simplex embeds in any prescribed single slot.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Rapid Filter AffinePlot CategoryTheory Simplicial

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {a : Weight I} {w : Witness a}
  {n m k : ℕ} {x y : I → Plot (D × P) n}

open scoped Classical in
def splice {X : Type} (S : Set I) (x y : I → X) (i : I) := if i ∈ S then x i else y i

lemma splice_mem {X : Type} {S : Set I} {i : I} (hi : i ∈ S) (x y : I → X) :
    splice S x y i = x i := by classical exact ite_eq_left hi

lemma splice_out {X : Type} {S : Set I} {i : I} (hi : i ∉ S) (x y : I → X) :
    splice S x y i = y i := by classical exact ite_eq_right hi

lemma Field.splice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : I → E → D} (h : Field w f) (k : Field w g) (S : Set I) :
    Field w (ThinArray.splice S f g) := by
  constructor
  · intro i
    by_cases hi : i ∈ S
    · rw [splice_mem hi]; exact h.smooth _
    · rw [splice_out hi]; exact k.smooth _
  · intro n
    obtain ⟨u,hu,h₁⟩ := h.norm n
    obtain ⟨v,hv,h₂⟩ := k.norm n
    refine ⟨_,rate_add hu hv,?_⟩
    intro i z
    by_cases hi : i ∈ S
    · rw [splice_mem hi]
      exact (h₁ i z).mono le_rfl (le_add_of_nonneg_right (h₂ i z).nonneg)
    · rw [splice_out hi]
      exact (h₂ i z).mono le_rfl (le_add_of_nonneg_left (h₁ i z).nonneg)

lemma PlotOver.splice (h : PlotOver w x) (k : PlotOver w y) (S : Set I) :
    PlotOver w (ThinArray.splice S x y) := by
  constructor
  · obtain ⟨u,hu,h₁⟩ := h.smooth
    obtain ⟨v,hv,h₂⟩ := k.smooth
    refine ⟨_,hu.splice hv S,?_⟩
    filter_upwards [h₁,h₂] with i hi hj
    by_cases h : i ∈ S
    · simp only [splice_mem h]; exact hi
    · simp only [splice_out h]; exact hj
  · obtain ⟨R,hr,hR⟩ := h.supports
    obtain ⟨T,ht,hT⟩ := k.supports
    refine ⟨max R T,hr.trans (le_max_left ..),?_⟩
    intro i t
    by_cases hi : i ∈ S
    · rw [splice_mem hi]
      exact fixes_le (hR _ _) (box_le le_rfl hr (le_max_left ..))
    · rw [splice_out hi]
      exact fixes_le (hT _ _) (box_le le_rfl ht (le_max_right ..))

namespace Simplex

lemma ext {σ τ : Simplex a D P n} (h : ∀ i, σ.val i = τ.val i) : σ = τ :=
  Subtype.ext (funext h)

def combine (S : Set I) (σ τ : Simplex a D P n) : Simplex a D P n :=
  ⟨splice S σ.val τ.val,by
    obtain ⟨v,h⟩ := σ.property
    obtain ⟨w,k⟩ := τ.property
    exact ⟨_,(h.relax (v.left w)).splice (k.relax (v.right w)) S⟩⟩

def mask (S : Set I) (σ : Simplex a D P n) := combine S σ base

def single (a : Weight I) (i : I) (σ : Plot (D × P) n) : Simplex a D P n :=
  ⟨splice {i} (fun _ => σ) (fun _ => Plot.constant),a.initial,by
    apply (PlotOver.constant _).eventually
    filter_upwards [eventually_cofinite_ne i] with j hj
    exact (splice_out (S:={i}) hj (fun _ => σ) (fun _ => Plot.constant)).symm⟩

lemma combine_mem {S : Set I} {i : I} (hi : i ∈ S) (σ τ : Simplex a D P n) :
    (combine S σ τ).val i = σ.val i := splice_mem hi _ _

lemma combine_out {S : Set I} {i : I} (hi : i ∉ S) (σ τ : Simplex a D P n) :
    (combine S σ τ).val i = τ.val i := splice_out hi _ _

lemma mask_mem {S : Set I} {i : I} (hi : i ∈ S) (σ : Simplex a D P n) :
    (mask S σ).val i = σ.val i := combine_mem hi _ _

lemma mask_out {S : Set I} {i : I} (hi : i ∉ S) (σ : Simplex a D P n) :
    (mask S σ).val i = Plot.constant := combine_out hi _ _

lemma single_eq (a : Weight I) (i : I) (σ : Plot (D × P) n) :
    (single a i σ).val i = σ := splice_mem (Set.mem_singleton i) (fun _ => σ) (fun _ => Plot.constant)

lemma single_ne (a : Weight I) {i j : I} (h : j ≠ i) (σ : Plot (D × P) n) :
    (single a i σ).val j = Plot.constant := splice_out (S:={i}) h (fun _ => σ) (fun _ => Plot.constant)

end Simplex

lemma pull_constant {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Fin (m+1) → Point n) : (Plot.constant (E:=E)).pull v = Plot.constant := by
  apply Plot.ext
  intro t
  rw [Plot.pull_apply,constant_value,constant_value,constant_value,mul_inv_cancel]

variable [ProperSpace D] [ProperSpace P]

namespace Simplex

lemma pull_comp (σ : Simplex a D P n) (u : Fin (m+1) → Point n) (v : Fin (k+1) → Point m) :
    (σ.pull u).pull v = σ.pull (fun i => bary u (v i)) :=
  ext (fun i => (σ.val i).pull_comp u v)

lemma pull_id (σ : Simplex a D P n) : σ.pull corner = σ := ext fun i => (σ.val i).pull_identity

lemma mask_pull (S : Set I) (σ : Simplex a D P n) (u : Fin (m+1) → Point n) :
    (mask S σ).pull u = mask S (σ.pull u) := by
  apply ext
  intro i
  change ((mask S σ).val i).pull u = _
  by_cases hi : i ∈ S
  · rw [mask_mem hi,mask_mem hi];rfl
  · rw [mask_out hi,mask_out hi,pull_constant]

lemma single_pull (a : Weight I) (i : I) (σ : Plot (D × P) n) (u : Fin (m+1) → Point n) :
    (single a i σ).pull u = single a i (σ.pull u) := by
  apply ext
  intro j
  change ((single a i σ).val j).pull u = _
  by_cases hi : j = i
  · subst j;rw [single_eq,single_eq]
  · rw [single_ne _ hi,single_ne _ hi,pull_constant]

end Simplex

def simultaneous (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [ProperSpace D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P] : SSet.{0} where
  obj s := Simplex a D P s.unop.len
  map f := ↾fun σ => σ.pull (fun i => corner (f.unop.toOrderHom i))
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro σ
    exact Simplex.pull_id σ
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro σ
    change σ.pull _ = (σ.pull _).pull _
    rw [Simplex.pull_comp]
    simp only [bary_corner]
    rfl

lemma face_eq (σ : Simplex a D P (n+1)) (j : Fin (n+2)) :
    (simultaneous a D P).δ j σ = σ.face j := rfl

end HaefligerThurston.ThinArray
