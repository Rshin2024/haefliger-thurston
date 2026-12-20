import ThinPlotCriterion

/-!
# The integral comparison isomorphism with tail bar homology

This is induced by evaluation at the vertices. The comparison is
surjective in all positive degrees, and injective assuming just the
lower array vanishing and ordinary vanishing in the degree tested.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Placement.Linear CategoryTheory.Limits Tail

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {a : Weight I} {p n : ℕ}

def tailComplex (G : Type) [Group G] : Assembly.Complex (Bar G) where
  chain k := Bar.grade G k ⊓ Bar.reduced G
  d := Bar.diff G
  down _ _ h := ⟨Bar.diff_grade h.1,Bar.reduced_closed G _ h.2⟩
  sq _ _ _ := Bar.diff_sq _

def evaluateAll : (family a D P).A →+ Bar (tails a D P) :=
  Model.extend (M:=family a D P) (fun n x => read n (generator x))

lemma evaluate_insert (v : Chains a D P n) :
    evaluateAll ((family a D P).insert n v) = read n v := by
  apply AffinePlot.on_support (evaluateAll.toIntLinearMap.comp ((family a D P).insert n)) (read n) v
  intro x _
  change evaluateAll ((family a D P).insert n (Model.basis (M:=family a D P) x)) =
    read n (generator x)
  rw [Model.insert_basis,evaluateAll,Model.extend_gen]

lemma evaluate_base (a : Weight I) (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (n : ℕ) : evaluateAll (Model.gen ((family a D P).base (n+1))) = 0 := by
  rw [evaluateAll,Model.extend_gen,read_generator]
  apply AffinePlot.Stairs.bar_degenerate
  have e : vertices (Simplex.base : Simplex a D P (n+1)) = fun _ => 1 := by
    funext j
    have he : (Simplex.base : Simplex a D P (n+1)).sample (AffinePlot.corner j) = 1 :=
      Subtype.ext (funext fun _ => constant_value (AffinePlot.corner j))
    exact (congrArg (project a) he).trans (map_one _)
  change Refinement.Tuples.Degenerate (List.ofFn
    (vertices (Simplex.base : Simplex a D P (n+1))))
  rw [e,List.ofFn_succ,List.ofFn_succ]
  exact .repeated _ _

lemma evaluate_reduced {z : (family a D P).A} (h : z ∈ (family a D P).block (n+1)) :
    evaluateAll ((family a D P).clean z) = evaluateAll z := by
  apply Refinement.eq_of_span (f:=evaluateAll.comp ((family a D P).clean)) (g:=evaluateAll) _ h
  rintro _ ⟨x,rfl⟩
  rw [AddMonoidHom.comp_apply,Model.clean_gen,Model.red,map_sub,evaluate_base,sub_zero]

def comparison (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    Assembly.ChainMap (family a D P).complex (tailComplex (tails a D P)) where
  f := evaluateAll
  grade n z hz := by
    cases n with
    | zero =>
      have e := hz
      change z ∈ (family a D P).grade 0 at e
      rw [Model.grade_zero,AddSubgroup.mem_bot] at e
      rw [e,map_zero]
      exact AddSubgroup.zero_mem _
    | succ n =>
      have e := Model.insert_extract ((family a D P).grade_le _ hz)
      nth_rw 1 [← e]
      rw [evaluate_insert]
      exact ⟨read_grade _,Bar.positive_reduced (read_grade _)⟩
  commute n z hz := by
    have e := Model.insert_extract ((family a D P).grade_le _ hz)
    cases n with
    | zero =>
      have he : z ∈ (family a D P).grade 0 := hz
      rw [Model.grade_zero,AddSubgroup.mem_bot] at he
      simp only [he,map_zero]
    | succ n =>
      let v := (family a D P).extract (n+1) z
      suffices H : Bar.diff _ (evaluateAll ((family a D P).insert _ v)) =
          evaluateAll ((family a D P).d ((family a D P).insert _ v)) by
        rw [show (family a D P).insert _ v = z from e] at H
        exact H
      rw [← Model.insert_bd,evaluate_insert,evaluate_insert]
      exact read_boundary _

theorem comparison_onto (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] (p : ℕ) :
    Function.Surjective ((comparison a D P).map (p+1)) := by
  apply (comparison a D P).map_surjective_iff _ |>.mpr
  intro z hz
  obtain ⟨v,hv,he⟩ := lift_cycle hz.1.1 hz.2
  let M := family a D P
  have h : M.bd p v = 0 := hv
  refine ⟨M.clean (M.insert (p+1) v),⟨Model.clean_block (Model.insert_block _),?_⟩,?_⟩
  · change M.d _ = 0
    rw [← Model.clean_d,← Model.insert_bd,h,map_zero,map_zero]
  · change evaluateAll _ - z ∈ _
    rw [evaluate_reduced (Model.insert_block _),evaluate_insert,he,sub_self]
    exact AddSubgroup.zero_mem _

theorem comparison_injective (low : Lower a D P (p+1)) (ho : IsZero
    ((AffinePlot.simplicial (D × P)).homology (ModuleCat.of ℤ ℤ) (p+1))) :
    Function.Injective ((comparison a D P).map (p+1)) := by
  apply (comparison a D P).map_injective_iff _ |>.mpr
  intro z hz he
  let M := family a D P
  let v := M.extract (p+1) z
  have e : M.insert (p+1) v = z := Model.insert_extract (M.grade_le _ hz.1)
  have hv : M.bd p v = 0 := by
    apply M.insert_injective p
    rw [Model.insert_bd,e,map_zero]
    exact hz.2
  obtain ⟨w,hw,h⟩ := he
  change Bar.diff _ w = evaluateAll z at h
  have h₀ : Bar.diff _ w = read (p+1) v := h.trans ((congrArg evaluateAll e.symm).trans
    (evaluate_insert v))
  obtain ⟨u,hu⟩ := (bounds_iff_tail low ho (v:=v) hv).mpr ⟨w,hw.1,h₀⟩
  have hd : M.bd (p+1) u = v := hu
  refine ⟨M.clean (M.insert (p+2) u),Model.clean_block (Model.insert_block _),?_⟩
  change M.d _ = z
  rw [← Model.clean_d,← Model.insert_bd,hd,e,Model.clean_grade hz.1]

def comparisonIso (low : Lower a D P (p+1)) (ho : IsZero
    ((AffinePlot.simplicial (D × P)).homology (ModuleCat.of ℤ ℤ) (p+1))) :
    (family a D P).complex.H (p+1) ≃+ Bar.Homology (Bar.reduced (tails a D P)) (p+1) :=
  AddEquiv.ofBijective ((comparison a D P).map (p+1))
    ⟨comparison_injective low ho,comparison_onto _ _ _ _⟩

end HaefligerThurston.ThinArray
