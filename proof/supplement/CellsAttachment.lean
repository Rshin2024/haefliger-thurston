import CellsCorner

/-! An elementary filtration step for families of maps.
Projection to the quotient identifies only rim points, where the
prescribed homotopy already depends on the projected value. -/
noncomputable section
namespace HaefligerThurston.Cells
open scoped unitInterval Topology
open Metric

variable {Y P Q : Type} [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q]
    {j n : ℕ}

namespace Attachment
variable (a : Attachment n P Q)

def product (j : ℕ) : C((Cell j × Cell n) × P,Cell j × Q) :=
  ⟨fun z => (z.1.1,a.chart (z.1.2,z.2)),by fun_prop⟩

variable [CompactSpace P]

include a in
lemma compact : CompactSpace Q := by
  constructor
  rw [←Set.range_eq_univ.mpr a.onto]
  exact isCompact_range a.chart.continuous

variable [T2Space Q]

lemma quotient (j : ℕ) : Topology.IsQuotientMap (a.product j) := by
  refine .of_surjective_continuous ?_ (a.product j).continuous
  rintro ⟨t,q⟩
  obtain ⟨⟨s,p⟩,rfl⟩ := a.onto q
  exact ⟨((t,s),p),rfl⟩

lemma side_map : ∃ w : C(Skin n × P,P), ∀ t p, a.base (w (t,p)) = a.chart (inc n t,p) := by
  have hw (z : Skin n × P) := a.side (inc n z.1,z.2) (edge n z.1).property
  choose f e using hw
  have emb := a.base.continuous.isClosedEmbedding a.inj
  have c : Continuous f := by
    apply emb.isEmbedding.continuous_iff.mpr
    have eq : a.base ∘ f = fun z => a.chart (inc n z.1,z.2) := funext e
    rw [eq]
    fun_prop
  exact ⟨⟨f,c⟩,fun t p => e (t,p)⟩

omit [CompactSpace P] [T2Space Q] in
lemma factors (w : C(Skin n × P,P))
    (h : ∀ t p, a.base (w (t,p)) = a.chart (inc n t,p)) (u : C(Cell j × P,Y))
    (g : C((Cell j × Cell n) × P,Y))
    (e : ∀ x t p, g ((x,inc n t),p) = u (x,w (t,p))) :
    Function.FactorsThrough g (a.product j) := by
  rintro ⟨⟨x,b⟩,p⟩ ⟨⟨x',c⟩,q⟩ eq
  change (x,a.chart (b,p)) = (x',a.chart (c,q)) at eq
  obtain ⟨rfl,ha⟩ := Prod.mk.inj eq
  rcases a.same _ _ ha with he|⟨hb,hc⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rfl
  obtain ⟨s,rfl⟩ := boundary_point (u:=b) hb
  obtain ⟨t,rfl⟩ := boundary_point (u:=c) hc
  have same : w (s,p) = w (t,q) :=
    a.inj ((h s p).trans (ha.trans (h t q).symm))
  rw [e,e,same]

include a in
theorem extend [T2Space P] (left : FamilyFills Y P j) (both : FamilyFills Y P (j+n)) :
    FamilyFills Y Q j := by
  intro f
  let b : C(Skin j × P,Y) := ⟨fun z => f (z.1,a.base z.2),by fun_prop⟩
  obtain ⟨u,hu⟩ := left b
  obtain ⟨w,hw⟩ := a.side_map
  let r : C((Skin j × Cell n) × P,Y) :=
    ⟨fun z => f (z.1.1,a.chart (z.1.2,z.2)),by fun_prop⟩
  let s : C((Cell j × Skin n) × P,Y) :=
    ⟨fun z => u (z.1.1,w (z.1.2,z.2)),by fun_prop⟩
  have agree (t : Skin j) (v : Skin n) (p : P) :
      r ((t,inc n v),p) = s ((inc j t,v),p) := by
    change f (t,a.chart (inc n v,p)) = u (inc j t,w (v,p))
    rw [hu]
    exact congrArg (fun x => f (t,x)) (hw v p).symm
  obtain ⟨g,hg,hs⟩ := RimBox.fill r s both agree
  have h : Function.FactorsThrough g (a.product j) := a.factors w hw u g hs
  let q := a.quotient j
  refine ⟨q.lift g h,fun t p => ?_⟩
  obtain ⟨⟨v,z⟩,rfl⟩ := a.onto p
  exact (ContinuousMap.congr_fun (q.lift_comp g h) ((inc j t,v),z)).trans (hg t v z)

end Attachment

end HaefligerThurston.Cells
