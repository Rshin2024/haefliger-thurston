import HigherRealRatLocal

/-! Enlarging a finite-dimensional target by the support of finitely
many chosen CE fillings. No uniform bound on their sizes is needed. -/

noncomputable section
namespace HaefligerThurston.RationalCE.Local
open WeightedCE Hopf ExteriorAlgebra

variable {K L M : Type} [LieRing K] [LieAlgebra ℚ K] [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {k : ℕ}

lemma outer_comp (f : L →ₗ⁅ℚ⁆ M) (g : K →ₗ⁅ℚ⁆ L) (z : E K) :
    outer f.toLinearMap (outer g.toLinearMap z) = outer (f.comp g).toLinearMap z := by
  induction z using CliffordAlgebra.left_induction with
  | algebraMap c => rw [outer_scalar,outer_scalar,outer_scalar]
  | add a b i j => simp only [map_add,i,j]
  | ι_mul z x ih => rw [outer_cons,outer_cons,outer_cons,ih];rfl

lemma pre_kill {f : L →ₗ⁅ℚ⁆ M} (h : WeightedCE.Kills f k) (g : K →ₗ⁅ℚ⁆ L) :
    WeightedCE.Kills (f.comp g) k := by
  intro z hz hd
  obtain ⟨y,hy,e⟩ := h _ (map_mem g.toLinearMap (fun _ _ => Submodule.mem_top) hz)
    (by rw [Hopf.CE.chain g hz,hd,map_zero])
  exact ⟨y,hy,e.trans (outer_comp f g z)⟩

lemma finite_support {z : E L} (h : z ∈ W ⊤ k) :
    ∃ S : Set L, S.Finite ∧ ∀ U : LieSubalgebra ℚ L, S ⊆ U →
      z ∈ W U.toSubmodule k := by
  induction h using W_induction with
  | scalar c => exact ⟨∅,Set.finite_empty,fun _ _ => scalar_mem _⟩
  | add _ _ _ _ _ i j =>
    obtain ⟨S,hs,es⟩ := i
    obtain ⟨T,ht,et⟩ := j
    refine ⟨S ∪ T,hs.union ht,fun U hU => ?_⟩
    exact Submodule.add_mem _ (es U (Set.Subset.trans Set.subset_union_left hU))
      (et U (Set.Subset.trans Set.subset_union_right hU))
  | cons _ x _ _ _ i =>
    obtain ⟨S,hs,es⟩ := i
    exact ⟨insert x S,hs.insert _,fun U hU =>
      cons_mem (hU (Set.mem_insert _ _)) (es U (Set.Subset.trans (Set.subset_insert _ _) hU))⟩

lemma lift_exterior (V : LieSubalgebra ℚ M) {y : E M} (hy : y ∈ W V.toSubmodule k) :
    ∃ z ∈ W (⊤ : Submodule ℚ V) k, outer V.incl.toLinearMap z = y := by
  have he : (⊤ : Submodule ℚ V).map V.incl.toLinearMap = V.toSubmodule := by
    apply Submodule.ext
    intro x
    constructor
    · rintro ⟨v,_,rfl⟩; exact v.property
    · intro h; exact ⟨⟨x,h⟩,Submodule.mem_top,rfl⟩
  rw [← he,W_map] at hy
  exact hy

lemma lift_boundary (V : LieSubalgebra ℚ M) (u : L →ₗ⁅ℚ⁆ V)
    (z : E L) (y : E M) (hy : y ∈ W V.toSubmodule (k+1))
    (he : d y = outer (V.incl.comp u).toLinearMap z) :
    ∃ w ∈ W (⊤ : Submodule ℚ V) (k+1), d w = outer u.toLinearMap z := by
  obtain ⟨w,hw,rfl⟩ := lift_exterior V hy
  refine ⟨w,hw,?_⟩
  apply ExteriorAlgebra.map_injective_field
    (f := V.incl.toLinearMap) (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  exact ((Hopf.CE.chain V.incl hw).symm.trans he).trans (outer_comp V.incl u z).symm

def toTarget (f : L →ₗ⁅ℚ⁆ M) (V : LieSubalgebra ℚ M) (h : ∀ x, f x ∈ V) :
    L →ₗ⁅ℚ⁆ V where
  toLinearMap := f.toLinearMap.codRestrict V.toSubmodule h
  map_lie' := by intro x y;exact Subtype.ext (f.map_lie x y)

lemma cycles_finite [FiniteDimensional ℚ L] (k : ℕ) :
    FiniteDimensional ℚ (Hopf.CE.cycles L k) := by
  have : FiniteDimensional ℚ (W (⊤ : Submodule ℚ L) k) := by
    rw [W_top];infer_instance
  exact Submodule.finiteDimensional_of_le
    (show Hopf.CE.cycles L k ≤ W ⊤ k from inf_le_left)

lemma kill_basis {f : L →ₗ⁅ℚ⁆ M} {I : Type} (b : Module.Basis I ℚ (Hopf.CE.cycles L k))
    (h : ∀ i, ∃ y ∈ W (⊤ : Submodule ℚ M) (k+1),
      d y = outer f.toLinearMap (b i).val) :
    WeightedCE.Kills f k := by
  let φ := (Hopf.CE.boundaries M k).mkQ.comp (Hopf.CE.mapCycles f k)
  have he : φ = 0 := by
    apply b.ext
    intro i
    exact (Submodule.Quotient.mk_eq_zero (Hopf.CE.boundaries M k)).mpr (h i)
  intro z hz hd
  let x : Hopf.CE.cycles L k := ⟨z,hz,hd⟩
  exact (Submodule.Quotient.mk_eq_zero (Hopf.CE.boundaries M k)).mp
    (show φ x = 0 by rw [he];rfl)

theorem finite_target [FiniteDimensional ℚ L] [LieRing.IsNilpotent M]
    {f : L →ₗ⁅ℚ⁆ M} (h : WeightedCE.Kills f k) :
    ∃ V : LieSubalgebra ℚ M, FiniteDimensional ℚ V ∧
      ∃ u : L →ₗ⁅ℚ⁆ V, V.incl.comp u = f ∧ WeightedCE.Kills u k := by
  have := cycles_finite (L:=L) k
  let b := Module.finBasis ℚ (Hopf.CE.cycles L k)
  choose y hy he using fun i => h (b i).val (b i).property.1 (b i).property.2
  choose S hs es using fun i => finite_support (hy i)
  let a := Module.finBasis ℚ L
  let U := Set.range (fun i => f (a i)) ∪ ⋃ i, S i
  have hu : U.Finite := (Set.finite_range _).union (Set.finite_iUnion hs)
  let V := close U
  have hv (x : L) : f x ∈ V := by
    rw [← a.sum_repr x,map_sum]
    apply V.sum_mem
    intro i _
    rw [map_smul]
    exact V.smul_mem _ (inside (Or.inl ⟨i,rfl⟩))
  let u := toTarget f V hv
  have hu' : V.incl.comp u = f := by ext; rfl
  refine ⟨V,close_finite hu,u,hu',kill_basis b (fun i => ?_)⟩
  have hi : S i ⊆ V := fun x hx => inside (Or.inr (Set.mem_iUnion.mpr ⟨i,hx⟩))
  exact lift_boundary V u _ _ (es i V hi) (by rw [hu'];exact he i)

end HaefligerThurston.RationalCE.Local
