import FiniteCritical.HurDetection

/-! From a free nullhomotopy of a map of the sphere to an extension
over the ball. This uses the concrete retraction in HurPrism. -/
noncomputable section
namespace FiniteOrderTools.Closed
open scoped Topology unitInterval
open Hur
variable {k n : ℕ} {X : Type} [TopologicalSpace X] {x : X}

abbrev Boundary (k : ℕ) := SphereGlue.Edge k

namespace Extension

abbrev Pieces (k : ℕ) := S (k+1) ⊕ (I × Boundary k)

def cover (k : ℕ) : C(Pieces k,Prism.Edge (k+1)) :=
  ⟨Sum.elim (fun t => ⟨(0,t),Or.inl rfl⟩)
     (fun a => ⟨(a.1,a.2.val),Or.inr a.2.property⟩),by
    apply continuous_sum_dom.mpr
    constructor
    · exact (continuous_const.prodMk continuous_id).subtype_mk _
    exact (continuous_fst.prodMk continuous_snd.subtype_val).subtype_mk _⟩

lemma covers (k : ℕ) : Topology.IsQuotientMap (cover k) := by
  let _ : CompactSpace (Boundary k) := ⟨by
    rw [←Set.range_eq_univ.mpr (SphereGlue.cover_quotient k).surjective]
    exact isCompact_range (SphereGlue.cover k).continuous⟩
  refine Topology.IsQuotientMap.of_surjective_continuous ?_ (cover k).continuous
  rintro ⟨⟨r,t⟩,h⟩
  change r = 0 ∨ Rim t at h
  rcases h with rfl|h
  · exact ⟨Sum.inl t,rfl⟩
  exact ⟨Sum.inr (r,⟨t,h⟩),rfl⟩

def along (x : X) (H : C(I × Boundary k,X)) : C(Pieces k,X) :=
  ⟨Sum.elim (fun _ => x) H,continuous_sum_dom.mpr ⟨continuous_const,H.continuous⟩⟩

lemma consistent {H : C(I × Boundary k,X)} (h : ∀ z, H (0,z) = x) :
    Function.FactorsThrough (along x H) (cover k) := by
  intro a b e
  have he := congrArg Subtype.val e
  rcases a with t|⟨r,t⟩ <;> rcases b with u|⟨s,u⟩
  · rfl
  · change (0,t) = (s,u.val) at he
    have es := (Prod.mk.inj he).1
    subst s
    exact (h u).symm
  · change (r,t.val) = (0,u) at he
    have er := (Prod.mk.inj he).1
    subst r
    exact h t
  change (r,t.val) = (s,u.val) at he
  obtain ⟨rfl,et⟩ := Prod.mk.inj he
  exact congrArg (fun v => H (r,v)) (Subtype.ext et)

lemma exists_extension (f : C(Boundary k,X)) (H : C(I × Boundary k,X))
    (h : ∀ z, H (0,z) = x) (e : ∀ z, H (1,z) = f z) :
    ∃ g : C(S (k+1),X), ∀ t : Boundary k, g t.val = f t := by
  let J := (covers k).lift (along x H) (consistent h)
  refine ⟨⟨fun t => J (Prism.retract (k+1) (1,t)),by fun_prop⟩,?_⟩
  intro t
  change J (Prism.retract (k+1) (cover k (.inr (1,t))).val) = f t
  rw [Prism.retract_fixed]
  exact (ContinuousMap.congr_fun ((covers k).lift_comp (along x H) (consistent h))
    (Sum.inr (1,t))).trans (e t)

end Extension

end FiniteOrderTools.Closed
