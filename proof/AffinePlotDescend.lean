import AffinePlotExtend

/-!
# The actual torus action and the deck ambiguity

Equivariant lifts descend to homeomorphisms of the unit torus. Two
lifts give the same action precisely when they differ by one constant
lattice translation. The compact input extension has no such ambiguity.
-/

noncomputable section
namespace HaefligerThurston.AffinePlot.Sheets
open Rapid Smooth Prefix.Phase Metric
open scoped Topology

variable {ι : Type} [Fintype ι]

lemma project_deck (v : Deck ι) (x : Space ι) :
    project (v.val + x) = project x := by
  funext i
  obtain ⟨k,hk⟩ := integer_coord v i
  have h : ((v.val i : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨k,by simpa only [zsmul_eq_mul,mul_one] using hk⟩
  simp only [project,PiLp.add_apply,AddCircle.coe_add,h,zero_add]

def representative (t : UnitAddTorus ι) := ((project_quotient ι).surjective t).choose

lemma project_rep (t : UnitAddTorus ι) : project (representative t) = t :=
  ((project_quotient ι).surjective t).choose_spec

def below (g : Lifts ι) (t : UnitAddTorus ι) := project (action g (representative t))

lemma below_project (g : Lifts ι) (x : Space ι) :
    below g (project x) = project (action g x) := by
  classical
  let v : Deck ι := ⟨representative (project x) - x,period_fiber (project_rep _)⟩
  have e : representative (project x) = v.val+x := (sub_add_cancel _ _).symm
  rw [below,e,action_deck,project_deck]

lemma below_continuous (g : Lifts ι) : Continuous (below g) := by
  apply (project_quotient ι).continuous_iff.mpr
  rw [show below g ∘ project = project ∘ action g from funext (below_project g)]
  exact (project_quotient ι).continuous.comp (action_smooth g).continuous

lemma below_inverse (g : Lifts ι) : Function.LeftInverse (below g⁻¹) (below g) := by
  intro t
  obtain ⟨x,rfl⟩ := (project_quotient ι).surjective t
  rw [below_project,below_project,action_inv]

def onTorus (g : Lifts ι) : Homeomorph (UnitAddTorus ι) (UnitAddTorus ι) where
  toFun := below g
  invFun := below g⁻¹
  left_inv := below_inverse g
  right_inv := by intro t; simpa only [inv_inv] using below_inverse g⁻¹ t
  continuous_toFun := below_continuous g
  continuous_invFun := below_continuous g⁻¹

def descend : Lifts ι →* Equiv.Perm (UnitAddTorus ι) where
  toFun g := (onTorus g).toEquiv
  map_one' := by
    apply Equiv.ext
    intro t
    obtain ⟨x,rfl⟩ := (project_quotient ι).surjective t
    exact below_project 1 x
  map_mul' g h := by
    apply Equiv.ext
    intro t
    obtain ⟨x,rfl⟩ := (project_quotient ι).surjective t
    change below (g*h) (project x) = below g (below h (project x))
    rw [below_project,below_project,below_project]
    rfl

lemma descend_project (g : Lifts ι) (x : Space ι) :
    descend g (project x) = project (action g x) := below_project _ _

theorem deck_ambiguity (g h : Lifts ι) :
    descend g = descend h ↔ ∃ v : Deck ι, ∀ x, action g x = v.val + action h x := by
  classical
  constructor
  · intro e
    have hk (x) : action g x - action h x ∈ Deck ι :=
      period_fiber (by rw [← descend_project,← descend_project,e])
    let v : Space ι → ↥(Deck ι) := fun x => ⟨_,hk x⟩
    have hv : Continuous v := ((action_smooth g).continuous.sub
      (action_smooth h).continuous).subtype_mk _
    refine ⟨v 0,?_⟩
    intro x
    have he : v x = v 0 := (inferInstance : PreconnectedSpace (Space ι)).constant hv
    rw [← he]
    exact (sub_add_cancel _ _).symm
  · rintro ⟨v,hv⟩
    apply Equiv.ext
    intro t
    obtain ⟨x,rfl⟩ := (project_quotient ι).surjective t
    rw [descend_project,descend_project,hv,project_deck]

def extendTorus : Pieces ι →* Equiv.Perm (UnitAddTorus ι) := descend.comp extend

theorem extendTorus_injective (ι : Type) [Fintype ι] :
    Function.Injective (extendTorus (ι:=ι)) := by
  intro g h e
  obtain ⟨v,hv⟩ := (deck_ambiguity (extend g) (extend h)).mp e
  have sm (u : Pieces ι) : ‖action (extend u) 0‖ < 1/8 := by
    rw [extend_near u (by norm_num)]
    exact mem_ball_zero_iff.mp ((fixes u).mapsTo (mem_ball_self (by norm_num)))
  have e₀ : v = 0 := by
    apply short_lattice
    rw [eq_sub_of_add_eq (hv 0).symm]
    exact (norm_sub_le ..).trans_lt (by linarith [sm g,sm h])
  apply extend_injective ι
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change action (extend g) x = action (extend h) x
  simpa only [e₀,AddSubgroup.coe_zero,zero_add] using hv x

end HaefligerThurston.AffinePlot.Sheets
