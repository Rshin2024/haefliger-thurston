import PlacePlan

/-!
# Packing is an injective homomorphism on the actual supported arrays

The value at each point is fixed by the chart and outside rules.
These rules imply multiplicativity, faithfulness, and equality off
the image of any finite exceptional set of slots.
-/

noncomputable section
namespace HaefligerThurston.Placement
open Rapid Set Metric Real Filter

variable {I S E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : I → S} {U : I → Set E} {x v : I → Diff E} {y z : S → Diff E}

lemma pack_eq_at (h : Pack s U x y) (k : Pack s U v z) (o : S)
    (e : ∀ i, s i = o → x i = v i) : y o = z o := by
  apply FaithfulSMul.eq_of_smul_eq_smul (α:=E)
  intro p
  change act (y o) p = act (z o) p
  by_cases a : ∃ i, s i = o ∧ p ∈ U i
  · obtain ⟨i,rfl,hp⟩ := a
    rw [h.chart _ _ hp,k.chart _ _ hp,e _ rfl]
  · have hn : ∀ i, s i = o → p ∉ U i := fun i b c => a ⟨i,b,c⟩
    rw [h.outside o p hn,k.outside o p hn]

lemma pack_unique (h : Pack s U x y) (k : Pack s U x z) : y = z :=
  funext fun _ => pack_eq_at h k _ (fun _ _ => rfl)

lemma pack_mul (h : Pack s U x y) (k : Pack s U v z) (hv : ∀ i, Fixes (U i) (v i)) :
    Pack s U (x*v) (y*z) := by
  constructor
  · intro i p hp
    rw [Pi.mul_apply,Pi.mul_apply,acts,acts,Function.comp_apply,Function.comp_apply,
      k.chart i p hp,h.chart i _ ((hv i).mapsTo hp)]
  · intro o p hp
    rw [Pi.mul_apply,acts,Function.comp_apply,k.outside o p hp,h.outside o p hp]

lemma pack_cofinite (h : Pack s U x y) (k : Pack s U v z) (e : x =ᶠ[cofinite] v) :
    y =ᶠ[cofinite] z := by
  apply eventually_cofinite.mpr
  apply ((eventually_cofinite.mp e).image s).subset
  intro o ho
  by_contra hn
  exact ho (pack_eq_at h k o (fun i hi => by
    by_contra hv
    exact hn ⟨i,hv,hi⟩))

namespace Plan

variable {D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] (B : Plan I S) {K : ℝ}

def source (B : Plan I S) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P] (K : ℝ) :
    Subgroup (I → Diff (Space D P)) where
  carrier := {x | Both B.A x ∧ ∀ i, Fixes (window D P K (B.radius i)) (x i)}
  one_mem' := ⟨Both.one _,fun _ _ _ => rfl⟩
  mul_mem' := by
    rintro x y ⟨h,hf⟩ ⟨k,hg⟩
    exact ⟨h.mul k B.nonneg,fun i => (hf i).mul (hg i)⟩
  inv_mem' := by
    rintro x ⟨h,hf⟩
    exact ⟨h.inv,fun i => (hf i).inv⟩

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]

def collected (hK : 1 ≤ K) (x : B.source D P K) :=
  (B.assemble hK x.property.2 x.property.1).choose

lemma collection (hK : 1 ≤ K) (x : B.source D P K) :
    Both B.L (B.collected hK x) ∧ Pack B.owner (B.tile D P K) (B.image K x.val) (B.collected hK x) :=
  (B.assemble hK x.property.2 x.property.1).choose_spec

def gather (hK : 1 ≤ K) : B.source D P K →* (S → Diff (Space D P)) where
  toFun := B.collected hK
  map_one' := by
    apply pack_unique (B.collection hK _).2
    constructor
    · intro i z _
      change z = act (transform _ _ _ _ 1) z
      rw [map_one]; rfl
    · exact fun _ _ _ => rfl
  map_mul' x y := by
    have e : B.image K (x*y).val = B.image K x.val * B.image K y.val :=
      funext fun i => map_mul (transform K (B.L (B.owner i)) (B.D (B.owner i)) (B.q i))
        (x.val i) (y.val i)
    have h := (B.collection hK (x*y)).2
    rw [e] at h
    exact pack_unique h (pack_mul (B.collection hK x).2 (B.collection hK y).2
      (B.image_fixes hK y.property.2))

theorem gather_injective (hK : 1 ≤ K) :
    Function.Injective (B.gather (D:=D) (P:=P) hK) := by
  intro x y e
  have h := (B.collection hK x).2
  change B.collected hK x = B.collected hK y at e
  rw [e] at h
  apply Subtype.ext
  funext i
  apply (transform K (B.L (B.owner i)) (B.D (B.owner i)) (B.q i)).injective
  apply FaithfulSMul.eq_of_smul_eq_smul (α:=Space D P)
  intro p
  by_cases hp : p ∈ B.tile D P K i
  · exact (h.chart _ _ hp).symm.trans ((B.collection hK y).2.chart _ _ hp)
  · exact (B.image_fixes hK x.property.2 i _ hp).trans (B.image_fixes hK y.property.2 i _ hp).symm

theorem gather_congr (hK : 1 ≤ K) {x y : B.source D P K} (e : x.val =ᶠ[cofinite] y.val) :
    B.gather hK x =ᶠ[cofinite] B.gather hK y := by
  apply pack_cofinite (B.collection hK x).2 (B.collection hK y).2
  filter_upwards [e] with i hi
  rw [image,image,hi]

theorem gather_on (hK : 1 ≤ K) (x : B.source D P K) (i : I) {z : Space D P}
    (hz : z ∈ window D P K (B.radius i)) :
    act (B.gather hK x (B.owner i))
        (chart D P K (B.L (B.owner i)) (B.D (B.owner i)) (B.q i) z) =
      chart D P K (B.L (B.owner i)) (B.D (B.owner i)) (B.q i) (act (x.val i) z) := by
  exact ((B.collection hK x).2.chart i _ (B.chart_tile hK i hz)).trans (transform_chart ..)

theorem gather_over (hK : 1 ≤ K) (x : B.source D P K)
    {a : ThinArray.Weight S} (w : ThinArray.Witness a) (e : w.val = B.L) :
    ThinArray.Over w (fun i => linearChange (regroup D P) (B.gather hK x i)) := by
  obtain ⟨h,he⟩ := B.collection hK x
  refine ⟨?_,K,zero_le_one.trans hK,?_⟩
  · rw [e]
    exact regroup_both B.lower h
  · intro i
    rw [e]
    exact ThinArray.fixes_linear (regroup D P) (B.output_room he i) (fun _ hz => hz)

end Plan
end HaefligerThurston.Placement
