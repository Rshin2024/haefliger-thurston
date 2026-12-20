import Range.GBase

/-! # An extension by barycentric pivot corrections

For each vertex v we first prescribe all faces except the one opposite v.
The correction for a face i moves its weight to v and evaluates the missing
difference there. On an earlier face this difference is zero on K. Averaging
the resulting families with weights t_v gives all faces simultaneously.
-/
noncomputable section
namespace HTRange.Geo
open FiniteTransport Critical.Component
open scoped ContDiff

variable {n r h : ℕ} {K : Set (E n)}

/-- The linear conditions on the preliminary extension allow either sign. -/
private structure ScalarFamily (r : ℕ) (K : Set (E n)) (H : Δ h → E n → E n) : Prop where
  jets : Jets r H
  scalar : ∀ t x, x ∈ K → ∃ a : ℝ,
    fderiv ℝ (H t) x = a • ContinuousLinearMap.id ℝ (E n)
  flat : ∀ t x y, segment ℝ x y ⊆ K → fderiv ℝ (H t) y = fderiv ℝ (H t) x

namespace ScalarFamily
variable {H G : Δ h → E n → E n}

private lemma of_straight {A : ChartOn r (Δ h) K} (ha : Straight A) :
    ScalarFamily r K A.f := by
  refine ⟨A.jets,?_,ha.flat⟩
  intro t x hx
  obtain ⟨a,_,he⟩ := ha.scalar t x hx
  exact ⟨a,he⟩

private lemma precomp (hf : ScalarFamily r K H) {p : Δ h → Δ h} (hp : Continuous p) :
    ScalarFamily r K (H ∘ p) :=
  ⟨hf.jets.precomp hp, fun t => hf.scalar (p t), fun t => hf.flat (p t)⟩

private lemma diff (hf : ScalarFamily r K H) (hr : 1 ≤ r) (t : Δ h) :
    Differentiable ℝ (H t) :=
  (hf.jets.regular t).differentiable (by exact_mod_cast (show r ≠ 0 by omega))

private lemma add (hf : ScalarFamily r K H) (hr : 1 ≤ r) (hg : ScalarFamily r K G) :
    ScalarFamily r K (fun t => H t + G t) := by
  have eq (t x) := fderiv_add (hf.diff hr t x) (hg.diff hr t x)
  refine ⟨hf.jets.add hg.jets,?_,?_⟩
  · intro t x hx
    obtain ⟨a,ha⟩ := hf.scalar t x hx
    obtain ⟨b,hb⟩ := hg.scalar t x hx
    refine ⟨a+b,?_⟩
    rw [eq,ha,hb]
    exact (add_smul a b (ContinuousLinearMap.id ℝ (E n))).symm
  · intro t x y hxy
    rw [eq,eq,hf.flat t x y hxy,hg.flat t x y hxy]

private lemma smul (hf : ScalarFamily r K H) (hr : 1 ≤ r) {c : Δ h → ℝ}
    (hc : Continuous c) : ScalarFamily r K (fun t => c t • H t) := by
  have eq (t x) := fderiv_const_smul (hf.diff hr t x) (c t)
  refine ⟨hf.jets.smul hc,?_,?_⟩
  · intro t x hx
    obtain ⟨a,ha⟩ := hf.scalar t x hx
    exact ⟨c t * a,by rw [eq,ha,mul_smul]⟩
  · intro t x y hxy
    rw [eq,eq,hf.flat t x y hxy]

private lemma sub (hf : ScalarFamily r K H) (hr : 1 ≤ r) (hg : ScalarFamily r K G) :
    ScalarFamily r K (fun t => H t - G t) := by
  simpa only [sub_eq_add_neg,neg_one_smul] using
    hf.add hr (hg.smul hr (continuous_const (y := (-1:ℝ))))

private lemma sum (hr : 1 ≤ r) (F : Fin (h+1) → Δ h → E n → E n)
    (hf : ∀ v, ScalarFamily r K (F v)) (s : Finset (Fin (h+1))) :
    ScalarFamily r K (fun t => ∑ v ∈ s, F v t) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,sub_self] using (hf 0).sub hr (hf 0)
  | @insert v s hv ih =>
    simpa only [Finset.sum_insert hv] using (hf v).add hr ih

end ScalarFamily

/-- Transfer all the weight at i to the pivot v. -/
private def projectTo (v i : Fin (h+1)) (t : Δ h) : Δ h := by
  refine ⟨fun j => (t.val j + (if j = v then t.val i else 0)) -
    (if j = i then t.val i else 0),?_,?_⟩
  · intro j
    have hn : 0 ≤ (if j = v then t.val i else 0) := by
      split
      · exact t.property.1 _
      · exact le_rfl
    apply sub_nonneg.mpr
    split
    · next e => subst j; exact le_add_of_nonneg_right hn
    · exact add_nonneg (t.property.1 _) hn
  · simp [Finset.sum_sub_distrib,Finset.sum_add_distrib,t.property.2]

private lemma projectTo_cont (v i : Fin (h+1)) : Continuous (projectTo v i) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  have hc (k : Fin (h+1)) : Continuous (fun t : Δ h => t.val k) :=
    (continuous_apply k).comp continuous_subtype_val
  have hb (k : Fin (h+1)) : Continuous (fun t : Δ h => if j = k then t.val i else 0) := by
    by_cases e : j = k
    · simp only [ite_eq_left e]
      exact hc i
    · simp only [ite_eq_right e]
      exact continuous_const
  exact ((hc j).add (hb v)).sub (hb i)

private lemma projectTo_face (v i : Fin (h+1)) (hi : i ≠ v) (t : Δ h) :
    (projectTo v i t).val i = 0 := by simp [projectTo,hi]

private lemma projectTo_fixed (v i : Fin (h+1)) (t : Δ h) (hi : t.val i = 0) :
    projectTo v i t = t := by
  apply Subtype.ext
  funext j
  simp [projectTo,hi]

private lemma projectTo_other (v i j : Fin (h+1)) (hj : j ≠ v) (hji : j ≠ i) (t : Δ h) :
    (projectTo v i t).val j = t.val j := by simp [projectTo,hj,hji]

private lemma fill_away_from (hr : 1 ≤ r) (F : Fin (h+1) → ChartOn r (Δ h) K)
    (hf : ∀ i, Straight (F i))
    (agree : ∀ (t : Δ h) (i j : Fin (h+1)), t.val i = 0 → t.val j = 0 →
      Set.EqOn ((F i).f t) ((F j).f t) K)
    (v : Fin (h+1)) (s : Finset (Fin (h+1))) (hv : v ∉ s) :
    ∃ H : Δ h → E n → E n, ScalarFamily r K H ∧
      ∀ t i, i ∈ s → t.val i = 0 → Set.EqOn (H t) ((F i).f t) K := by
  induction s using Finset.induction_on with
  | empty => exact ⟨(F v).f,ScalarFamily.of_straight (hf v),fun _ _ hi => (Finset.notMem_empty _ hi).elim⟩
  | @insert i s hi ih =>
    have hvi : v ≠ i ∧ v ∉ s := by
      simpa only [Finset.mem_insert,not_or] using hv
    obtain ⟨H,hH,hs⟩ := ih hvi.2
    let p := projectTo v i
    let A := (F i).f ∘ p
    have hA : ScalarFamily r K A :=
      (ScalarFamily.of_straight (hf i)).precomp (projectTo_cont v i)
    have hP : ScalarFamily r K (H ∘ p) := hH.precomp (projectTo_cont v i)
    refine ⟨fun t => H t + (A t - H (p t)),hH.add hr (hA.sub hr hP),?_⟩
    intro t j hj ht x hx
    change H t x + ((F i).f (projectTo v i t) x - H (projectTo v i t) x) = (F j).f t x
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · rw [projectTo_fixed _ _ _ ht,add_sub_cancel]
    · have hjv : j ≠ v := fun e => hvi.2 (e ▸ hjs)
      have hji : j ≠ i := fun e => hi (e ▸ hjs)
      have ht' := (projectTo_other v i j hjv hji t).trans ht
      have he := agree _ i j (projectTo_face v i hvi.1.symm t) ht' hx
      rw [he, hs _ j hjs ht' hx, sub_self,add_zero]
      exact hs t j hjs ht hx

/-- Extend compatible facet maps to the simplex, preserving scalar spatial
derivatives and their constancy along segments in K. -/
theorem pivot_extension (hr : 1 ≤ r) (F : Fin (h+1) → ChartOn r (Δ h) K)
    (hf : ∀ i, Straight (F i))
    (agree : ∀ (t : Δ h) (i j : Fin (h+1)), t.val i = 0 → t.val j = 0 →
      Set.EqOn ((F i).f t) ((F j).f t) K) :
    ∃ H : Δ h → E n → E n, Jets r H ∧
      (∀ t i, t.val i = 0 → Set.EqOn (H t) ((F i).f t) K) ∧
      (∀ t x, x ∈ K → ∃ a : ℝ, fderiv ℝ (H t) x = a • ContinuousLinearMap.id ℝ (E n)) ∧
      ∀ t x y, segment ℝ x y ⊆ K → fderiv ℝ (H t) y = fderiv ℝ (H t) x := by
  choose H hH he using fun v =>
    fill_away_from hr F hf agree v (Finset.univ.erase v) (Finset.notMem_erase _ _)
  let B (v : Fin (h+1)) (t : Δ h) := t.val v • H v t
  have hB (v) : ScalarFamily r K (B v) :=
    (hH v).smul hr ((continuous_apply v).comp continuous_subtype_val)
  have hsum := ScalarFamily.sum hr B hB Finset.univ
  refine ⟨_,hsum.jets,?_,hsum.scalar,hsum.flat⟩
  intro t i ht x hx
  rw [Finset.sum_apply]
  calc
    _ = ∑ v, t.val v • (F i).f t x := by
      refine Finset.sum_congr rfl fun v _ => ?_
      change t.val v • H v t x = _
      by_cases hiv : i = v
      · subst v
        rw [ht,zero_smul,zero_smul]
      rw [he v t i (Finset.mem_erase.mpr ⟨hiv,Finset.mem_univ _⟩) ht hx]
    _ = (F i).f t x := by rw [← Finset.sum_smul,t.property.2,one_smul]

end HTRange.Geo
