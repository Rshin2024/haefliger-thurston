import FiniteCritical.HurDetection

/-!
# Shrinking the support of a based simplex

Expand cubical coordinates about any chosen point, clamping them to the
closed interval. At each stage the boundary maps into the boundary.
After passing through the simplex quotient, the resulting map is
constant outside any prescribed nonempty open subset of the simplex.
-/
noncomputable section
namespace FiniteOrderTools.FiniteGerms.Above
open Hur Filter Set
open scoped Topology unitInterval

variable {k : ℕ} {Y : Type} [TopologicalSpace Y] {y : Y}

abbrev Cubical (k : ℕ) (y : Y) := GenLoop (Fin k) Y y

lemma deform_cube (f : Cubical k y) {p : B k → B k} (hc : Continuous p)
    (hb : ∀ u i, u i = 0 ∨ u i = 1 → p u i = u i) :
    ∃ g : Cubical k y, GenLoop.Homotopic f g ∧ ∀ u, g u = f (p u) := by
  let h (z : I × B k) (i : Fin k) := Icc.convexComb (z.2 i) (p z.2 i) z.1
  have c : Continuous h := by
    apply continuous_pi
    intro i
    exact Icc.continuous_convexComb_prod.comp
      (((continuous_apply i).comp continuous_snd).prodMk
        ((((continuous_apply i).comp hc).comp continuous_snd).prodMk continuous_fst))
  have bound (s : I) (u : B k) (hu : u ∈ Cube.boundary (Fin k)) :
      h (s,u) ∈ Cube.boundary (Fin k) := by
    obtain ⟨i,hi⟩ := hu
    exact ⟨i,by simp only [h,hb u i hi,Icc.convexComb_eq]; exact hi⟩
  have last (u : B k) : h (1,u) = p u := funext fun _ => Icc.convexComb_one _ _
  let g : Cubical k y :=
    ⟨⟨fun u => f (p u),f.val.continuous.comp hc⟩,fun u hu =>
      f.property _ ((last u) ▸ bound 1 u hu)⟩
  refine ⟨g,⟨{
    toFun := fun z => f (h z)
    continuous_toFun := f.val.continuous.comp c
    map_zero_left := fun u => congrArg f.val (funext fun _ => Icc.convexComb_zero _ _)
    map_one_left := fun u => congrArg f.val (last u)
    prop' := fun s u hu => (f.property _ (bound s u hu)).trans (f.property u hu).symm
  }⟩,fun _ => rfl⟩

def expand (c : ℝ) (a v : I) : I :=
  projIcc 0 1 zero_le_one (a.val + c * (v.val - a.val))

lemma expand_end {c : ℝ} (hc : 1 ≤ c) (a v : I) (h : v = 0 ∨ v = 1) :
    expand c a v = v := by
  rcases h with rfl|rfl
  · apply projIcc_of_le_left
    change a.val + c * (0 - a.val) ≤ 0
    nlinarith [a.property.1]
  · apply projIcc_of_right_le
    change 1 ≤ a.val + c * (1 - a.val)
    nlinarith [a.property.2]

lemma expand_dist {c ε : ℝ} (hc : 0 < c) (he : 1 < c * ε) (a v : I)
    (h : ¬ (expand c a v = 0 ∨ expand c a v = 1)) : dist v a < ε := by
  have l : 0 < a.val + c * (v.val - a.val) :=
    lt_of_not_ge fun e => h (.inl (projIcc_of_le_left _ e))
  have u : a.val + c * (v.val - a.val) < 1 :=
    lt_of_not_ge fun e => h (.inr (projIcc_of_right_le _ e))
  rw [Subtype.dist_eq,Real.dist_eq,abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_left _ hc.le
    linarith [a.property.2]
  · apply lt_of_mul_lt_mul_left _ hc.le
    linarith [a.property.1]

lemma fit_cube (f : Cubical k y) {O : Set (B k)} (ho : IsOpen O) (hn : O.Nonempty) :
    ∃ g : Cubical k y, GenLoop.Homotopic f g ∧ ∀ u ∉ O, g u = y := by
  obtain ⟨a,ha⟩ := hn
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp ho a ha
  let c : ℝ := ε⁻¹ + 1
  have hc : 1 ≤ c := le_add_of_nonneg_left (inv_nonneg.mpr hε.le)
  have he : 1 < c * ε := by
    unfold c
    rw [add_mul,inv_mul_cancel₀ hε.ne',one_mul]
    exact lt_add_of_pos_right _ hε
  let p : B k → B k := fun u i => expand c (a i) (u i)
  have cp : Continuous p := by
    apply continuous_pi
    intro i
    exact continuous_projIcc.comp (continuous_const.add
      (continuous_const.mul ((continuous_apply i).subtype_val.sub continuous_const)))
  obtain ⟨g,hg,eg⟩ := deform_cube f cp (fun u i => expand_end hc _ _)
  refine ⟨g,hg,fun u hu => (eg u).trans (f.property _ ?_)⟩
  by_contra h
  apply hu
  apply hball
  exact (dist_pi_lt_iff hε).mpr fun i =>
    expand_dist (zero_lt_one.trans_le hc) he _ _ (fun e => h ⟨i,e⟩)

lemma fit_simplex {f : C(S k,Y)} (hf : Based y f) {U : Set (S k)}
    (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ (g : C(S k,Y)) (hg : Based y g),
      GenLoop.Homotopic (loop hf) (loop hg) ∧ ∀ v ∉ U, g v = y := by
  obtain ⟨v,hv⟩ := hn
  obtain ⟨u,rfl⟩ := box_surjective k v
  obtain ⟨g,hg,eg⟩ := fit_cube (loop hf) (ho.preimage (box k).continuous) ⟨u,hv⟩
  obtain ⟨q,hq,rfl⟩ := present g
  refine ⟨q,hq,hg,?_⟩
  intro v h
  obtain ⟨u,rfl⟩ := box_surjective k v
  exact eg u h

end FiniteOrderTools.FiniteGerms.Above
