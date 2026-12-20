import FiniteDirect.Order
import FiniteDirect.FramePatchExist

/-! Transition functions and their domains in the parameter variables. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology unitInterval ContDiff
open Hur Filter Set

variable {n m : ℕ} {X : Type} [TopologicalSpace X]
namespace Front
namespace Patch
variable {d : FramedCover n m X} {b : Buffer d} {x : X}
variable {p q : Patch n m} {i j k : IX m} {C : Param n m}

open Nerve

def Valid (p : Patch n m) (C : Param n m) : Prop :=
  C ∈ p.F.map.target ∧ ∀ i, p.root C ∈ (p.g i).map.source

lemma Fits.valid (h : p.Fits b x) : p.Valid (central d x) := by
  have h₁ := p.F.map.map_source h.source
  rw [h.central_eq] at h₁
  exact ⟨h₁,fun i => by rw [h.root];exact h.dom i⟩

lemma Valid.root_smooth (h : p.Valid C) : ContDiffAt ℝ FiniteDirect.order p.root C :=
  (p.F.back.contDiffAt (p.F.map.open_target.mem_nhds h.1)).snd

lemma Valid.near (h : p.Valid C) : ∀ᶠ z in 𝓝 C, p.Valid z :=
  (p.F.map.open_target.eventually_mem h.1).and (eventually_all.mpr fun i =>
    h.root_smooth.continuousAt.eventually ((p.g i).map.open_source.eventually_mem (h.2 i)))

lemma Valid.smooth (h : p.Valid C) (i : IX m) : ContDiffAt ℝ FiniteDirect.order (p.read i) C :=
  ((p.g i).smooth.contDiffAt ((p.g i).map.open_source.mem_nhds (h.2 i))).comp C h.root_smooth

lemma Valid.full (h : p.Valid C) :
    p.F.map.symm C = (C.1,p.root C) := by
  have hy := p.F.map.right_inv h.1
  have hy' : blend p.g (p.F.map.symm C) = C :=
    (congrFun p.law (p.F.map.symm C)).symm.trans hy
  have e : (p.F.map.symm C).1 = C.1 := (congrArg Prod.fst hy' : (blend p.g (p.F.map.symm C)).1 = C.1)
  exact Prod.ext e rfl

lemma Valid.forward (h : p.Valid C) :
    blend p.g (C.1,p.root C) = C := by
  rw [←h.full,←p.law]
  exact p.F.map.right_inv h.1

lemma Valid.mean (h : p.Valid C) : ∑ i, C.1 i (p.read i C) = C.2 :=
  congrArg Prod.snd h.forward

def switch (p : Patch n m) (i j : IX m) :=
  (p.g i).inverse.thenMap (p.g j)

lemma Valid.domain (h : p.Valid C) (i j : IX m) :
    p.read i C ∈ (p.switch i j).map.source :=
  ⟨(p.g i).map.map_source (h.2 i),by
    change (p.g i).map.symm ((p.g i).map (p.root C)) ∈ (p.g j).map.source
    rw [(p.g i).map.left_inv (h.2 i)]
    exact h.2 j⟩

lemma Valid.change_read (h : p.Valid C) (i j : IX m) :
    (p.switch i j).map (p.read i C) = p.read j C := by
  change (p.g j).map ((p.g i).map.symm ((p.g i).map (p.root C))) = _
  rw [(p.g i).map.left_inv (h.2 i)]
  rfl

open scoped Classical in
def edge (p : Patch n m) (i j : IX m) (C : Param n m) : Arrow (Model n) :=
  if h : p.read i C ∈ (p.switch i j).map.source then germ (p.switch i j) (p.read i C) h
  else unit (p.read i C)

lemma Valid.arrow (h : p.Valid C) (i j : IX m) :
    p.edge i j C = germ (p.switch i j) (p.read i C) (h.domain i j) := by
  simp only [edge,h.domain i j, ↓reduceDIte]

lemma Valid.arrow_cont (h : p.Valid C) (i j : IX m) : ContinuousAt (p.edge i j) C := by
  apply continuousAt_of_sheet (p.switch i j)
  · apply (h.smooth i).continuousAt.congr_of_eventuallyEq
    filter_upwards [h.near] with z hz
    rw [Function.comp_apply,hz.arrow i j,src_germ]
  · filter_upwards [h.near] with z hz
    rw [hz.arrow i j]
    exact ⟨hz.domain i j,rfl⟩

def leg (h : p.Valid C) (i : IX m) : Link (p.root C) (p.read i C) :=
  ⟨germ (p.g i) (p.root C) (h.2 i),rfl,rfl⟩

lemma Valid.ratio (h : p.Valid C) (i j : IX m) :
    p.edge i j C = ((leg h i).ratio (leg h j)).val := by
  have t := (leg h i).rev.witness (leg h j)
  exact unique_product (show RepresentsProduct (leg h i).rev.val (leg h j).val
    (p.edge i j C) from by
      rw [h.arrow i j]
      have hh : (p.g i).inverse.map (p.read i C) = p.root C :=
        (p.g i).map.left_inv (h.2 i)
      refine ⟨(p.g i).inverse,p.g j,p.read i C,(p.g i).map.map_source (h.2 i),
        (h.domain i j).2,rfl,?_,rfl⟩
      exact germ_eq.mpr ⟨hh.symm,EventuallyEq.rfl⟩) t

lemma Valid.prod (h : p.Valid C) (i j k : IX m) :
    RepresentsProduct (p.edge i j C) (p.edge j k C) (p.edge i k C) := by
  rw [h.ratio i j,h.ratio j k,h.ratio i k]
  exact (leg h i).ratio_witness (leg h j) (leg h k)

lemma Valid.self (h : p.Valid C) (i : IX m) :
    p.edge i i C = unit (p.read i C) := by
  rw [h.ratio,Link.ratio_self]
  rfl

lemma Valid.src_eq (h : p.Valid C) (i j : IX m) : src (p.edge i j C) = p.read i C :=
  (congrArg src (h.arrow i j)).trans rfl

lemma Valid.tgt_eq (h : p.Valid C) (i j : IX m) : tgt (p.edge i j C) = p.read j C :=
  (congrArg tgt (h.arrow i j)).trans (h.change_read i j)

end Patch

end Front
end FiniteOrderTools.FiniteGerms
