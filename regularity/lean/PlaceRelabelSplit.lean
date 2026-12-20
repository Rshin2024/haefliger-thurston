import PlaceRelabelPlan

/-!
# Finite partitions of the actual projected chains

On reduced chains an unused slot is zero. A finite partition therefore
reassembles exactly, with no mixed terms or corrections.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear
open Rapid ThinArray AffinePlot Set Filter Real
open ThinArray.Internal.Comparison (Values values admissible on_values)

variable {I J S E D P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {a : Weight I} {n p : ℕ}

def selected (a : Weight I) (U : Set I) : Weight U :=
  a.pull Subtype.val Subtype.val_injective.tendsto_cofinite

def includeSet (a : Weight I) (U : Set I) : Relabel (selected a U) a :=
  ⟨⟨Subtype.val,Subtype.val_injective⟩,1,zero_lt_one,fun _ => (one_mul _).symm.le⟩

lemma selected_over {w : Witness a} {x : I → Plot (D × P) n} (h : PlotOver w x) (U : Set I) :
    PlotOver (w.pull (Subtype.val : U → I) Subtype.val_injective.tendsto_cofinite)
      (x ∘ Subtype.val) := by
  obtain ⟨u,hu,he⟩ := h.smooth
  obtain ⟨R,hr,hR⟩ := h.supports
  refine ⟨⟨u ∘ Subtype.val,⟨fun _ => hu.smooth _,?_⟩,
    Subtype.val_injective.tendsto_cofinite.eventually he⟩,R,hr,fun _ => hR _⟩
  intro k
  obtain ⟨c,hc,he⟩ := hu.norm k
  exact ⟨_,hc.copy Subtype.val,fun _ => he _⟩

def subValues {G : Type} [AddCommGroup G] (U : Set I) : (I → G) →+ (U → G) where
  toFun x := x ∘ Subtype.val
  map_zero' := rfl
  map_add' _ _ := rfl

lemma Rows.selectedGrowth (R : Rows a S) (U : Set I) :
    Assembly.Rates.Growth (R.owner ∘ Subtype.val) (selected a U).val := by
  obtain ⟨C,D,hc,hd,h⟩ := R.growth
  refine ⟨C,D,hc,hd,?_⟩
  intro t o r hr ht
  rw [← Finset.card_map (includeSet a U).slot]
  apply h _ _ _ hr
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
  exact ht j hj

def Rows.part (R : Rows a S) (U : Set I) : Rows (selected a U) S where
  owner := R.owner ∘ Subtype.val
  L := R.L
  D := R.D
  low := R.low
  mid := R.mid
  floor _ := R.floor _
  cap _ := R.cap _
  growth := R.selectedGrowth U

lemma Rows.part_parallel (R : Rows a S) (U : Set I) :
    (includeSet a U).Parallel (R.part U).defaultPlan R.defaultPlan :=
  ⟨fun _ => rfl,rfl,rfl⟩

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]

def takeSet (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] (U : Set I) :
    Assembly.ChainMap (slots a D P).Q (slots (selected a U) D P).Q where
  f := subValues U
  grade _ _ hz := by
    apply on_values hz
    intro x
    obtain ⟨w,hw⟩ := x.property
    exact admissible (selected_over hw U)
  commute _ _ _ := rfl

def part (t : I → J) (j : J) := {i | t i = j}

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] in
lemma selected_hit (t : I → J) (z : Values I (D × P)) (i : I) :
    (includeSet a (part t (t i))).zeroExtend (subValues (part t (t i)) z) i = z i :=
  (includeSet a (part t (t i))).zero_hit (subValues (part t (t i)) z) ⟨i,rfl⟩

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] in
lemma selected_miss (t : I → J) (z : Values I (D × P)) (i : I) {j : J} (h : j ≠ t i) :
    (includeSet a (part t j)).zeroExtend (subValues (part t j) z) i = 0 := by
  apply Relabel.zero_miss
  rintro ⟨x,rfl⟩
  exact h (Eq.symm x.property)

theorem partition [Fintype J] (t : I → J) (x : (slots a D P).Q.H p) :
    ∑ j, ((includeSet a (part t j)).projected D P).map p
      ((takeSet a D P (part t j)).map p x) = x := by
  classical
  obtain ⟨v,rfl⟩ := (slots a D P).Q.cls_surj p x
  simp only [Assembly.ChainMap.map_cls]
  rw [← map_sum]
  apply congrArg ((slots a D P).Q.cls p)
  apply Subtype.ext
  change ((slots a D P).Q.cycles p).subtype _ = v.val
  rw [map_sum]
  funext i
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem (t i) (Finset.mem_univ _)]
  · exact selected_hit (a:=a) t v.val i
  exact fun j _ hj => selected_miss (a:=a) t v.val i hj

end HaefligerThurston.Placement.Linear
