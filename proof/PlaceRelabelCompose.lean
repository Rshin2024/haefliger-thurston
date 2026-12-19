import PlaceRelabelCharts

/-!
# Composition and regrouping of weighted slots by outer row
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear.Relabel
open Rapid ThinArray AffinePlot Set Filter Real
open Assembly.Address (All)

variable {I J K S D P : Type}
  {a : Weight I} {b : Weight J} {c : Weight K} {p : ℕ}

def comp (g : Relabel b c) (f : Relabel a b) : Relabel a c where
  slot := f.slot.trans g.slot
  bound := by
    obtain ⟨C,hC,hf⟩ := f.bound
    obtain ⟨D,hD,hg⟩ := g.bound
    exact ⟨D*C,mul_pos hD hC,fun i => (hg _).trans
      ((mul_le_mul_of_nonneg_left (hf i) hD.le).trans_eq (mul_assoc _ _ _).symm)⟩

lemma extend_comp {X : Type} [AddCommGroup X] (g : Relabel b c) (f : Relabel a b) (x : I → X) :
    g.zeroExtend (f.zeroExtend x) = (g.comp f).zeroExtend x := by
  funext k
  by_cases e : k ∈ range g.slot
  · obtain ⟨j,rfl⟩ := e
    rw [g.zero_hit]
    by_cases h : j ∈ range f.slot
    · obtain ⟨i,rfl⟩ := h
      exact (f.zero_hit _ _).trans ((g.comp f).zero_hit _ _).symm
    have hk : g.slot j ∉ range (g.comp f).slot := by
      rintro ⟨i,hi⟩
      exact h ⟨i,g.slot.injective hi⟩
    rw [f.zero_miss _ h,zero_miss _ _ hk]
  rw [g.zero_miss _ e,zero_miss _ _ (show k ∉ range (g.comp f).slot by
    rintro ⟨i,rfl⟩
    exact e ⟨_,rfl⟩)]

abbrev Fiber (o : I → S) (s : S) := {i : I // o i = s}

abbrev Grouped (o : I → S) := All (Fiber o)

def rowWeight (a : Weight I) (o : I → S) : Weight (Grouped o) where
  val j := a.val j.2.val
  positive _ := a.positive _
  proper t := (a.proper t).preimage (Equiv.sigmaFiberEquiv o).injective.injOn

def flatten (a : Weight I) (o : I → S) : Relabel (rowWeight a o) a :=
  ⟨(Equiv.sigmaFiberEquiv o).toEmbedding,1,zero_lt_one,fun _ => (one_mul _).symm.le⟩

def group (a : Weight I) (o : I → S) : Relabel a (rowWeight a o) :=
  ⟨(Equiv.sigmaFiberEquiv o).symm.toEmbedding,1,zero_lt_one,fun _ => (one_mul _).symm.le⟩

lemma flatten_extend {X : Type} [AddCommGroup X] (a : Weight I) (o : I → S) (x : I → X) :
    (flatten a o).zeroExtend ((group a o).zeroExtend x) = x := by
  funext i
  exact ((flatten a o).zero_hit _ ((group a o).slot i)).trans ((group a o).zero_hit _ _)

lemma row_growth (o : I → S) (h : Assembly.Rates.Growth o a.val) :
    Assembly.Rates.Growth Sigma.fst (rowWeight a o).val := by
  obtain ⟨C,D,hc,hd,k⟩ := h
  refine ⟨C,D,hc,hd,?_⟩
  intro u s t ht he
  rw [← Finset.card_map (flatten a o).slot]
  apply k _ _ _ ht
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
  exact ⟨j.2.property.trans (he _ hj).1,(he _ hj).2⟩

variable [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

lemma project_comp (g : Relabel b c) (f : Relabel a b) (x : (slots a D P).Q.H p) :
    (g.projected D P).map p ((f.projected D P).map p x) =
      ((g.comp f).projected D P).map p x := by
  obtain ⟨z,rfl⟩ := (slots a D P).Q.cls_surj _ x
  simp only [Assembly.ChainMap.map_cls]
  exact congrArg ((slots c D P).Q.cls p) (Subtype.ext (g.extend_comp f z.val))

lemma flatten_surjective (o : I → S) :
    Function.Surjective (((flatten a o).projected D P).map p) := by
  intro x
  refine ⟨((group a o).projected D P).map p x,?_⟩
  obtain ⟨z,rfl⟩ := (slots a D P).Q.cls_surj _ x
  simp only [Assembly.ChainMap.map_cls]
  exact congrArg ((slots a D P).Q.cls p) (Subtype.ext (flatten_extend a o z.val))

end HaefligerThurston.Placement.Linear.Relabel
