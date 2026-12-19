import ThinArrayWeight
import RapidRecipe

/-!
# The group of compactly supported thin arrays

The first factor holds the narrow directions, and the second holds the
passive directions. The product norm is the maximum norm. Identity,
multiplication and inverse are operations on actual diffeomorphisms.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Rapid Set Metric Filter Real

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {a : Weight I} {w w' : Witness a} {R S u v : ℝ}

def box (D P : Type) [NormedAddCommGroup D] [NormedAddCommGroup P] (w R : ℝ) : Set (D × P) :=
  closedBall 0 (exp (-w)*R) ×ˢ closedBall 0 R

omit [NormedSpace ℝ D] [NormedSpace ℝ P] in
lemma box_iff {x : D × P} : x ∈ box D P u R ↔ ‖x.1‖ ≤ exp (-u)*R ∧ ‖x.2‖ ≤ R := by
  simp only [box,mem_prod,mem_closedBall_zero_iff]

omit [NormedSpace ℝ D] [NormedSpace ℝ P] in
lemma box_le (h : u ≤ v) (hr : 0 ≤ R) (hs : R ≤ S) : box D P v R ⊆ box D P u S := by
  intro x hx
  obtain ⟨hx,hy⟩ := box_iff.mp hx
  exact box_iff.mpr ⟨hx.trans (mul_le_mul (exp_le_exp.mpr (neg_le_neg h)) hs hr
    (exp_pos _).le),hy.trans hs⟩

omit [NormedSpace ℝ D] [NormedSpace ℝ P] in
lemma box_ball (hu : 0 ≤ u) (hr : 0 ≤ R) : box D P u R ⊆ closedBall 0 R := by
  intro x hx
  obtain ⟨hx,hy⟩ := box_iff.mp hx
  rw [mem_closedBall_zero_iff,Prod.norm_def]
  exact max_le (hx.trans (mul_le_of_le_one_left hr (exp_le_one_iff.mpr (neg_nonpos.mpr hu)))) hy

lemma fixes_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Diff E}
    {U V : Set E} (h : Fixes U g) (e : U ⊆ V) : Fixes V g := fun _ hx => h _ (fun p => hx (e p))

lemma fits (g : Diff (D × P)) (u : ℝ) (hu : 0 ≤ u) :
    ∃ R : ℝ, 0 ≤ R ∧ Fixes (box D P u R) g := by
  obtain ⟨t,ht⟩ := Rapid.support g
  obtain ⟨b,he⟩ := exists_nat_ge t
  have hb := ht.enlarge he
  refine ⟨exp u*b,by positivity,fixes_le (Inside.fixes hb) ?_⟩
  intro x hx
  rw [mem_closedBall_zero_iff,Prod.norm_def] at hx
  rw [box_iff,← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]
  exact ⟨(le_max_left ..).trans hx,((le_max_right ..).trans hx).trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_exp_iff.mpr hu))⟩

structure Over (w : Witness a) (x : I → Diff (D × P)) : Prop where
  decay : Both w.val x
  supports : ∃ R : ℝ, 0 ≤ R ∧ ∀ i, Fixes (box D P (w.val i) R) (x i)

variable {x y : I → Diff (D × P)}

lemma Over.one (w : Witness a) : Over w (1:I → Diff (D × P)) :=
  ⟨Both.one w.val,0,le_rfl,fun _ _ _ => rfl⟩

lemma Over.relax (h : Over w x) (hw : w'.val ≤ w.val) : Over w' x := by
  obtain ⟨R,hr,hR⟩ := h.supports
  exact ⟨h.decay.along id hw,R,hr,fun i => fixes_le (hR i) (box_le (hw i) hr le_rfl)⟩

lemma Over.mul (h : Over w x) (k : Over w y) : Over w (x*y) := by
  obtain ⟨R,hr,hR⟩ := h.supports
  obtain ⟨S,hs,hS⟩ := k.supports
  exact ⟨h.decay.mul k.decay w.nonneg, max R S,hr.trans (le_max_left ..),
    fun i => (fixes_le (hR i) (box_le le_rfl hr (le_max_left ..))).mul
      (fixes_le (hS i) (box_le le_rfl hs (le_max_right ..)))⟩

lemma Over.inv (h : Over w x) : Over w x⁻¹ := by
  obtain ⟨R,hr,hR⟩ := h.supports
  exact ⟨h.decay.inv,R,hr,fun i => (hR i).inv⟩

lemma Over.uniform (h : Over w x) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ i, Inside (x i).val R := by
  obtain ⟨R,hr,hR⟩ := h.supports
  exact ⟨R,hr,fun i => (fixes_le (hR i) (box_ball (w.nonneg i) hr)).inside⟩

lemma Over.congr [ProperSpace D] [ProperSpace P] (h : Over w x) (e : x =ᶠ[cofinite] y) :
    Over w y := by
  obtain ⟨R,hr,hR⟩ := h.supports
  choose S hs hS using fun i => fits (y i) (w.val i) (w.nonneg i)
  obtain ⟨b,hb⟩ := ((eventually_cofinite.mp e).image S).exists_le
  refine ⟨h.decay.congr e,max R b,hr.trans (le_max_left ..),?_⟩
  intro i
  by_cases q : x i = y i
  · rw [← q]
    exact fixes_le (hR i) (box_le le_rfl hr (le_max_left ..))
  · have u : S i ≤ b := hb _ ⟨i,q,rfl⟩
    exact fixes_le (hS i) (box_le le_rfl (hs i) (u.trans (le_max_right ..)))

def arrays (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P] :
    Subgroup (I → Diff (D × P)) where
  carrier := {x | ∃ w : Witness a, Over w x}
  one_mem' := ⟨a.initial,Over.one _⟩
  mul_mem' := by
    rintro x y ⟨u,h⟩ ⟨v,k⟩
    exact ⟨u.meet v,(h.relax (u.left v)).mul (k.relax (u.right v))⟩
  inv_mem' := by
    rintro x ⟨u,h⟩
    exact ⟨u,h.inv⟩

lemma arrays_iff : x ∈ arrays a D P ↔ ∃ w : Witness a, Over w x := Iff.rfl

lemma arrays_common (a : Weight I) (s : Finset (arrays a D P)) :
    ∃ w : Witness a, ∀ u ∈ s, Over w u.val := by
  choose f hf using fun u : arrays a D P => arrays_iff.mp u.property
  obtain ⟨w,hw⟩ := common s f
  exact ⟨w,fun u hu => (hf u).relax (hw u hu)⟩

end HaefligerThurston.ThinArray
