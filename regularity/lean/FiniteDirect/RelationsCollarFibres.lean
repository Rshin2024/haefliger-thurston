import FiniteDirect.RelationsPlot

/-!
# Fibres of the collar parametrization

The middle block detects positive time and its unique label. The last
block then recovers the sphere point. The remaining fibres are exactly
the attachment fibres over the first block.
-/

noncomputable section
namespace FiniteDirect.Recovery.Relations
open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms
open FiniteTransport Filter Set
open scoped Topology unitInterval

namespace Collar
variable {J ι Y : Type} {k : ℕ} {K : Set (J → ℝ)}

abbrev Pieces (K : Set (J → ℝ)) (ι : Type) (k : ℕ) := ↥K ⊕ (ι × I × Edge k)

def point (a : ι → C(Edge k,↥K)) : Pieces K ι k → Space J ι k :=
  Sum.elim (fun y => start k y.val)
    (fun p => collar p.1 (a p.1 p.2.2).val p.2.1 p.2.2)

lemma zero (c : ι) (y : J → ℝ) (x : Edge k) :
    collar c y 0 x = start k y := by
  simp [collar,start]

lemma one (c : ι) (y : J → ℝ) (x : Edge k) :
    collar c y 1 x = edge c x.val.val := by
  simp [collar,edge]

lemma at_base {c : ι} {y z : J → ℝ} {t : I} {x : Edge k}
    (e : collar c y t x = start k z) : t = 0 ∧ y = z := by
  have he := congrArg (fun w : Space J ι k => w.2.1 c) e
  change (t : ℝ) * axis c c = 0 at he
  rw [axis_self,mul_one] at he
  have ht : t = 0 := Subtype.ext he
  rw [ht,zero] at e
  exact ⟨ht,congrArg Prod.fst e⟩

lemma away {c d : ι} {y z : J → ℝ} {t s : I} {x v : Edge k}
    (ht : t ≠ 0) (e : collar c y t x = collar d z s v) :
    c = d ∧ t = s ∧ x = v := by
  have he := congrArg (fun w : Space J ι k => w.2.1 c) e
  change (t : ℝ) * axis c c = (s : ℝ) * axis d c at he
  rw [axis_self,mul_one] at he
  have hne : (t : ℝ) ≠ 0 := fun eq => ht (Subtype.ext eq)
  have hc : c = d := by
    by_contra hcd
    rw [axis_ne hcd,mul_zero] at he
    exact hne he
  subst d
  rw [axis_self,mul_one] at he
  have hs : t = s := Subtype.ext he
  subst s
  have hp : (t : ℝ) • x.val.val = (t : ℝ) • v.val.val :=
    congrArg (fun w : Space J ι k => w.2.2) e
  exact ⟨rfl,rfl,Subtype.ext (Subtype.ext (smul_right_injective _ hne hp))⟩

variable [TopologicalSpace Y]

def values (g : C(↥K,Y)) (H : ι → C(I × Edge k,Y)) : Pieces K ι k → Y :=
  Sum.elim g (fun p => H p.1 p.2)

theorem agrees (a : ι → C(Edge k,↥K)) (g : C(↥K,Y)) (H : ι → C(I × Edge k,Y))
    (ha : ∀ c x, H c (0,x) = g (a c x)) :
    Function.FactorsThrough (values g H) (point a) := by
  rintro (y|⟨c,t,x⟩) (z|⟨d,s,v⟩) e
  · exact congrArg g (Subtype.ext (congrArg Prod.fst e))
  · change start k y.val = collar d (a d v).val s v at e
    obtain ⟨rfl,hy⟩ := at_base e.symm
    exact (congrArg g (Subtype.ext hy)).symm.trans (ha d v).symm
  · change collar c (a c x).val t x = start k z.val at e
    obtain ⟨rfl,hz⟩ := at_base e
    exact (ha c x).trans (congrArg g (Subtype.ext hz))
  change collar c (a c x).val t x = collar d (a d v).val s v at e
  by_cases ht : t = 0
  · subst t
    rw [zero] at e
    obtain ⟨rfl,hy⟩ := at_base e.symm
    exact (ha c x).trans ((congrArg g (Subtype.ext hy)).symm.trans (ha d v).symm)
  obtain ⟨rfl,rfl,rfl⟩ := away ht e
  rfl

section
variable [TopologicalSpace ι] [DiscreteTopology ι]

theorem point_continuous (a : ι → C(Edge k,↥K)) : Continuous (point a) := by
  apply continuous_sum_dom.mpr
  constructor
  · exact continuous_subtype_val.prodMk (continuous_const.prodMk continuous_const)
  apply continuous_prod_of_discrete_left.mpr
  intro c
  let f : I × Edge k → ℝ := fun p => p.1.val
  have ht : Continuous f := continuous_fst.subtype_val
  have h₁ : Continuous (fun p : I × Edge k => (a c p.2).val) :=
    ((a c).continuous.comp continuous_snd).subtype_val
  have h₂ : Continuous (fun p : I × Edge k => p.2.val.val) :=
    continuous_snd.subtype_val.subtype_val
  have h₃ : Continuous (fun _ : I × Edge k => axis c) := continuous_const
  exact ((continuous_const.sub ht).smul h₁).prodMk ((ht.smul h₃).prodMk (ht.smul h₂))

theorem values_continuous (g : C(↥K,Y)) (H : ι → C(I × Edge k,Y)) :
    Continuous (values g H) := by
  exact continuous_sum_dom.mpr
    ⟨g.continuous,continuous_prod_of_discrete_left.mpr (fun c => (H c).continuous)⟩

end

end Collar
end FiniteDirect.Recovery.Relations
