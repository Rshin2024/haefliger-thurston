import HopfMorph
import HopfPairing
import HopfFunctional

/-!
# A CE chain representing the leading commutator class

Each element of the total-weight filtration has a degree-two CE chain.
Its boundary is the corresponding component of the logarithm downstairs.
A map of bands takes the word, modulo the next weight, to the value
of the target cocycle on the mapped chain.
-/

noncomputable section
namespace HaefligerThurston.Hopf.Positive
open WeightedCE WeightedCE.Grading Band Local Local.Integral
open scoped commutatorElement IsMulCommutative

variable {L M G H : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [Group G] [Group H] {D : Grading L} {T : Grading M}
  {a b N U : ℤ} {ha : 0 ≤ a} {hb : 0 ≤ b} {ts : Terms}
  {P : Positive ts D N ha G} {R : Positive ts T U hb H}
  {i j k m : ℕ} {x y z : D.Slice a N ha} {u v w : Extension G}

open ExteriorAlgebra

def cocycle (P : Positive ts D N ha G) (m : ℕ) : PairTest (D.Slice a N ha) (P.Center m) where
  b := P.raw m
  left := P.raw_add
  right := P.add_raw
  skew x y := P.raw_skew x y m
  cyclic x y z := P.raw_cyclic x y z m

lemma component_mul (hm : 1 ≤ m) (hu : u ∈ P.F m) (hv : v ∈ P.F m) :
    component m (P.log (u*v)) = component m (P.log u) + component m (P.log v) := by
  have e := (law_ord (ts:=ts) (P.log_F hu) (P.log_F hv)).higher (show m < m+m by omega)
  rw [map_sub,sub_eq_zero,map_add] at e
  rw [P.log_mul,e]

namespace Morphism
variable (f : Morphism P R)

def test (m : ℕ) : E (D.Slice a N ha) →+ R.Center m :=
  (R.cocycle m).test.comp (ExteriorAlgebra.map f.lie.toLinearMap).toLinearMap.toAddMonoidHom

lemma test_pair (m : ℕ) (x y : D.Slice a N ha) :
    f.test m (ι ℚ x * ι ℚ y) = R.raw m (f.lie x) (f.lie y) := by
  change (R.cocycle m).test (ExteriorAlgebra.map f.lie.toLinearMap (ι ℚ x * ι ℚ y)) = _
  rw [map_mul,map_apply_ι,map_apply_ι,PairTest.test_pair]
  rfl

lemma test_cycle (kill : Kills f.lie 2) {c : E (D.Slice a N ha)}
    (hc : c ∈ W ⊤ 2) (he : d c = 0) (m : ℕ) : f.test m c = 0 := by
  obtain ⟨z,hz,h⟩ := kill c hc he
  change (R.cocycle m).test (ExteriorAlgebra.map f.lie.toLinearMap c) = 0
  rw [← h]
  exact (R.cocycle m).boundary hz

def Represents (m : ℕ) (u : Extension G) :=
  ∃ c ∈ W (⊤ : Submodule ℚ (D.Slice a N ha)) 2,
    d c = ι ℚ (component m (P.log u)) ∧ R.read (f.test m c) = R.π m (f.push u)

lemma leading_pair (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hu : ord i (P.log u)) (hv : ord j (P.log v)) :
    R.read (f.test (i+j) (ι ℚ (component i (P.log u)) * ι ℚ (component j (P.log v)))) =
      R.π (i+j) (f.push ⁅u,v⁆) := by
  have ex := f.homogeneous (hom_component (P.log u) i)
  have ey := f.homogeneous (hom_component (P.log v) j)
  have hu' := f.preserves hu.rest
  have hv' := f.preserves hv.rest
  rw [map_sub] at hu' hv'
  rw [f.test_pair, R.raw_hom hi hj ex ey, ite_eq_left rfl,
    R.read_value hi hj le_rfl ex.ord ey.ord, map_commutatorElement,
    map_commutatorElement, ← R.pair_log, f.log_push,f.log_push,
    R.pair_same_left hj le_rfl hu' (f.preserves hv),
    R.pair_same_right hi le_rfl ex.ord hv']

lemma represents_generator (hu : u ∈ P.generators m) : f.Represents m u := by
  obtain ⟨i,j,hi,hj,hm,u,v,hu,hv,rfl⟩ := hu
  rcases hm.eq_or_lt with rfl|h
  · refine ⟨ι ℚ (component i (P.log u)) * ι ℚ (component j (P.log v)),
      cons_mem Submodule.mem_top (single_mem Submodule.mem_top),?_,f.leading_pair hi hj hu hv⟩
    rw [d_pair,P.log_comm,component_commLog P.pos P.norm hu hv]
  · refine ⟨0,Submodule.zero_mem _,?_,?_⟩
    · rw [map_zero, (P.log_order hu hv).higher h, map_zero]
    · rw [map_zero, R.read_zero, eq_comm, R.π_one]
      exact f.push_F (P.member hi hj h hu hv)

lemma represents (hm : 1 ≤ m) (hu : u ∈ P.F m) : f.Represents m u := by
  unfold F at hu
  induction hu using Subgroup.closure_induction with
  | mem x hx => exact f.represents_generator hx
  | one =>
    exact ⟨0,Submodule.zero_mem _,by rw [P.log_one,map_zero,map_zero,map_zero],
      by rw [map_zero,R.read_zero,map_one,map_one]⟩
  | mul x y hx hy ix iy =>
    obtain ⟨a,ha,da,ea⟩ := ix
    obtain ⟨b,hb,db,eb⟩ := iy
    refine ⟨a+b,Submodule.add_mem _ ha hb,?_,?_⟩
    · rw [map_add,da,db,component_mul hm hx hy,map_add]
    · rw [map_add,R.read_add,ea,eb,map_mul,map_mul]
  | inv x _ ix =>
    obtain ⟨a,ha,da,ea⟩ := ix
    refine ⟨-a,Submodule.neg_mem _ ha,?_,?_⟩
    · rw [map_neg,da,P.log_inv,map_neg,map_neg]
    · rw [map_neg,R.read_neg,ea,map_inv,map_inv]

/-- A zero map on Lie homology raises the total weight of every
lifted relation by at least one. -/
theorem raise_weight (kill : Kills f.lie 2) (hm : 1 ≤ m)
    (hu : u ∈ P.F m) (he : u.x = 1) : f.push u ∈ R.F (m+1) := by
  obtain ⟨c,hc,dc,e⟩ := f.represents hm hu
  have hz : P.log u = 0 := by
    apply P.stage.exp.injective
    rw [P.exp_log, he]
    exact P.stage.model.exp_zero.symm
  rw [hz,map_zero,map_zero] at dc
  rw [← R.π_one, ← e,f.test_cycle kill hc dc,R.read_zero]

end Morphism
end HaefligerThurston.Hopf.Positive
