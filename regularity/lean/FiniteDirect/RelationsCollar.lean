import FiniteDirect.RelationsCollarFibres

/-!
# Attaching finitely many collars to a compact set

The quotient is taken only in the parameter space. The target Y may be
an arbitrary topological space. In particular the conclusion imposes no
separation axiom on a germ space.
-/

noncomputable section
namespace FiniteDirect.Recovery.Relations
open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms
open FiniteTransport Filter Set
open scoped Topology unitInterval

namespace Collar
variable {J ι Y : Type} {k : ℕ} {K : Set (J → ℝ)}

variable [Fintype ι]

lemma compact (hK : IsCompact K) (a : ι → C(Edge k,↥K)) : IsCompact (range (point a)) := by
  let _ : TopologicalSpace ι := ⊥
  let _ : DiscreteTopology ι := ⟨rfl⟩
  let _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  let _ : CompactSpace (Edge k) := ⟨by
    rw [← Set.range_eq_univ.mpr (cover_quotient k).surjective]
    exact isCompact_range (cover k).continuous⟩
  exact isCompact_range (point_continuous a)

def board (hK : IsCompact K) (a : ι → C(Edge k,↥K)) : Board J ι k where
  carrier := range (point a)
  compact := compact hK a
  ends c x := ⟨.inr (c,1,x),one c (a c x).val x⟩

lemma starts (hK : IsCompact K) (a : ι → C(Edge k,↥K)) (y : J → ℝ) (hy : y ∈ K) :
    start k y ∈ (board hK a).carrier :=
  ⟨.inl ⟨y,hy⟩,rfl⟩

lemma includes (hK : IsCompact K) (a : ι → C(Edge k,↥K)) (c : ι) (t : I) (x : Edge k) :
    collar c (a c x).val t x ∈ (board hK a).carrier :=
  ⟨.inr (c,t,x),rfl⟩

/-- A continuous function on the base and a continuous family on each collar
glue whenever the time-zero functions agree at the attaching maps. -/
theorem glue [TopologicalSpace Y] (hK : IsCompact K) (a : ι → C(Edge k,↥K))
    (g : C(↥K,Y)) (H : ι → C(I × Edge k,Y))
    (ha : ∀ c x, H c (0,x) = g (a c x)) :
    ∃ F : C(X (board hK a),Y),
      (∀ y : ↥K, F ⟨start k y.val,starts hK a y.val y.property⟩ = g y) ∧
      (∀ c t x, F ⟨collar c (a c x).val t x,includes hK a c t x⟩ = H c (t,x)) := by
  let _ : TopologicalSpace ι := ⊥
  let _ : DiscreteTopology ι := ⟨rfl⟩
  let _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  let _ : CompactSpace (Edge k) := ⟨by
    rw [← Set.range_eq_univ.mpr (cover_quotient k).surjective]
    exact isCompact_range (cover k).continuous⟩
  let q : C(Pieces K ι k,X (board hK a)) :=
    ⟨fun z => ⟨point a z,mem_range_self z⟩,(point_continuous a).subtype_mk _⟩
  have hq : Topology.IsQuotientMap q := by
    refine Topology.IsQuotientMap.of_surjective_continuous ?_ q.continuous
    rintro ⟨_,z,rfl⟩
    exact ⟨z,rfl⟩
  let f : C(Pieces K ι k,Y) := ⟨values g H,values_continuous g H⟩
  have he : Function.FactorsThrough f q :=
    fun _ _ eq => agrees a g H ha (congrArg Subtype.val eq)
  have hf (z : Pieces K ι k) : hq.lift f he (q z) = f z :=
    ContinuousMap.congr_fun (hq.lift_comp f he) z
  exact ⟨hq.lift f he,fun y => hf (.inl y),fun c t x => hf (.inr (c,t,x))⟩

lemma end_eq (hK : IsCompact K) (a : ι → C(Edge k,↥K)) (c : ι) (x : Edge k) :
    (⟨collar c (a c x).val 1 x,includes hK a c 1 x⟩ : X (board hK a)) =
      inc (board hK a) c x :=
  Subtype.ext (one c (a c x).val x)

/-- Reverse the given homotopies so that they are constant at time zero.
The free ends then have the originally prescribed values. -/
theorem extends_board (hK : IsCompact K) (a : ι → C(Edge k,↥K)) :
    Extends (board hK a) := by
  intro Z _ z H hc
  let V : ι → C(I × Edge k,Z) := fun c =>
    ⟨fun p => H c (p.2,unitInterval.symm p.1),
      (H c).continuous.comp
        (continuous_snd.prodMk (unitInterval.continuous_symm.comp continuous_fst))⟩
  have hV (c : ι) (x : Edge k) : V c (0,x) = ContinuousMap.const ↥K z (a c x) := by
    change H c (x,unitInterval.symm 0) = z
    rw [unitInterval.symm_zero,hc]
  obtain ⟨F,_,hf⟩ := glue hK a _ V hV
  refine ⟨F,fun c x => ?_⟩
  rw [← end_eq hK a c x,hf]
  change H c (x,unitInterval.symm 1) = _
  rw [unitInterval.symm_one]

lemma lift_base [TopologicalSpace Y] (hK : IsCompact K) (a : ι → C(Edge k,↥K))
    (g : C(↥K,Y)) :
    ∃ F : C(X (board hK a),Y), ∀ c x, F (inc (board hK a) c x) = g (a c x) := by
  let V : ι → C(I × Edge k,Y) := fun c =>
    ⟨fun p => g (a c p.2),g.continuous.comp ((a c).continuous.comp continuous_snd)⟩
  obtain ⟨F,_,hf⟩ := glue hK a g V (fun _ _ => rfl)
  refine ⟨F,fun c x => ?_⟩
  rw [← end_eq hK a c x]
  exact hf c 1 x

end Collar

/-- Attach all the marked copies by closed collars. The same compact board
works for the original map and all target spaces in the extension test. -/
theorem attach {J ι Y : Type} [Fintype J] [Fintype ι] [TopologicalSpace Y] {k : ℕ}
    (K : Set (J → ℝ)) (hK : IsCompact K) (g : C(↥K,Y)) (a : ι → C(Edge k,↥K)) :
    ∃ B : Board J ι k, Extends B ∧
      (∀ x ∈ K, start k x ∈ B.carrier) ∧
      (∀ c t x, collar c (a c x).val t x ∈ B.carrier) ∧
      ∃ F : C(X B,Y), ∀ c x, F (inc B c x) = g (a c x) :=
  ⟨Collar.board hK a,Collar.extends_board hK a,Collar.starts hK a,
    Collar.includes hK a,Collar.lift_base hK a g⟩

#print axioms attach

end FiniteDirect.Recovery.Relations
