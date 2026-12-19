import ThinPlotStraight

/-!
# Recovering simultaneous fillings from discrete tail fillings

First apply the normalization section inside the parameter simplex,
then straighten. On the tail this is exactly the chosen realization
of the vertex tuple. All discarded sets are finite and common to an
entire chain, with no dependence on individual parameter points.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open AffinePlot Refinement Filter Finsupp
open AffinePlot.Stairs (ordered sectionRaw section_natural)

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {a : Weight I} {n m : ℕ}

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] in
lemma slot_rep (g : arrays a D P) :
    (rep (ThinArray.project a g)).val =ᶠ[cofinite] g.val :=
  project_eq.mp (rep_eq _)

lemma restrict_sweep (σ : Simplex a D P n) (v : Fin (m+1) → Fin (n+1)) :
    ((restrict σ v).sweep high).val =ᶠ[cofinite] (model (vertices σ ∘ v)).val := by
  have e : ∀ᶠ i in cofinite, ∀ j : Fin (n+1),
      (rep (vertices σ j)).val i = (σ.val i).val (corner j) :=
    eventually_all.mpr (fun j => slot_rep (σ.sample (corner j)))
  filter_upwards [(restrict σ v).thin,e,model_eq (vertices σ ∘ v)] with i hi he hf
  change Prism.sweep ((restrict σ v).val i) high = _
  rw [Prism.sweep_high hi,hf]
  apply congrArg affine
  funext j
  change ((σ.val i).pull (corner ∘ v)).val (corner j) = _
  rw [Plot.pull_apply,bary_corner,Stairs.orient]
  simp only [Function.comp_apply,rawVertices,he]

lemma realize_read_gen (σ : Simplex a D P n) :
    remainder n (realize n (read n (generator σ))) =
      remainder n (straighten n (normalize n (generator σ))) := by
  let z := sectionRaw _ (n+1) (ordered n)
  have e : sectionRaw _ (n+1) (Tuples.word (List.ofFn (vertices σ))) =
      Tuples.reindex (vertices σ) z := by
    rw [show z = _ from rfl,section_natural,ordered,Tuples.reindex_word,
      List.map_ofFn,Function.comp_id]
  rw [read_generator]
  change remainder n (realize n (Tail.Bar.gen (List.ofFn (vertices σ)))) = _
  rw [realize_gen,e,modelRaw,Stairs.render_map,normalize_gen,draw]
  let b := (remainder (a:=a) (D:=D) (P:=P) n).comp (straighten n).toAddMonoidHom
  change remainder _ _ = b (Stairs.render _ z)
  rw [← render_target,← render_target]
  apply congrArg (fun F => Stairs.render F z)
  funext v
  change remainder n (generator (model (vertices σ ∘ v))) =
    remainder n (straighten n (generator (restrict σ v)))
  rw [straighten_gen]
  exact (remainder_generator (restrict_sweep σ v)).symm

theorem realize_read (v : Chains a D P n) :
    remainder n (realize n (read n v)) = remainder n (straighten n (normalize n v)) := by
  have he : v = ∑ σ ∈ v.support, v σ • generator σ := by
    simp only [generator,smul_single,smul_eq_mul,mul_one]
    exact v.sum_single.symm
  rw [he,map_sum,map_sum,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [map_zsmul,realize_read_gen]

theorem tail_comparison (v : Chains a D P (n+1)) (hv : boundary n v = 0) :
    ∃ u : Chains a D P (n+2),
      remainder (n+1) (boundary (n+1) u) = remainder (n+1) (realize (n+1) (read (n+1) v) - v) := by
  have e := normTrace_boundary v
  rw [hv,map_zero,add_zero] at e
  have h := prism_boundary (normalize _ v)
  rw [normalize_boundary,hv,map_zero,map_zero,add_zero] at h
  exact ⟨prism _ (normalize _ v) + normTrace _ v,by
    rw [map_add,map_add,h,e,← map_add,sub_add_sub_cancel,map_sub,map_sub,realize_read]⟩

theorem cofinite_filling {v : Chains a D P (n+1)} (hv : boundary n v = 0)
    {z : Tail.Bar (tails a D P)} (he : Tail.Bar.diff _ z = read (n+1) v) :
    ∃ (s : Finset I) (u : Chains a D P (n+2)), boundary (n+1) u = chop s (n+1) v := by
  obtain ⟨u,hu⟩ := tail_comparison v hv
  let w := realize (n+2) z - u
  have hw : remainder (n+1) (boundary (n+1) w) = remainder (n+1) v := by
    unfold w
    rw [map_sub,map_sub,realize_boundary,he,hu,map_sub,sub_sub_cancel]
  obtain ⟨s,hs⟩ := (remainder_eq.mp hw).exists
  exact ⟨s,chop s _ w,by rw [chop_boundary,hs]⟩

end HaefligerThurston.ThinArray
