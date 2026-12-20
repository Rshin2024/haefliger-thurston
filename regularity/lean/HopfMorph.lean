import HopfFiltration
import HopfDilation

/-!
# Maps and dilations of positive bands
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


structure Morphism (P : Positive ts D N ha G) (R : Positive ts T U hb H) where
  lie : D.Slice a N ha →ₗ⁅ℚ⁆ T.Slice b U hb
  preserves : ∀ {i : ℕ} {x}, ord i x → ord i (lie x)
  homogeneous : ∀ {i : ℕ} {x}, hom i x → hom i (lie x)

def projection (P : Positive ts D N ha G) (R : Positive ts T U hb H)
    (W : GradedMap D T) (hba : b ≤ a) (hUN : U ≤ N) : Morphism P R where
  lie := W.projection hba hUN
  preserves {i x} hx := mask_lower U (W.lower_image hx)
  homogeneous := by
    intro i x hx
    change T.mask U (W.f (Slice.incl x)) ∈ T.G i
    have h := W.degrees _ _ hx
    have e : T.mask U (W.f (Slice.incl x)) =
        if (i:ℤ) < U then W.f (Slice.incl x) else 0 :=
      mask_pure U (⟨_,_,h⟩ : Slot T)
    rw [e]
    split
    · exact h
    · exact Submodule.zero_mem _

lemma preserve_F (f : Extension G →* Extension H)
    (h : ∀ {i u}, ord i (P.log u) → ord i (R.log (f u))) (hu : u ∈ P.F m) :
    f u ∈ R.F m := by
  have he : P.F m ≤ (R.F m).comap f := by
    rw [F,Subgroup.closure_le]
    rintro _ ⟨i,j,hi,hj,hij,u,v,hu,hv,rfl⟩
    rw [SetLike.mem_coe,Subgroup.mem_comap,map_commutatorElement]
    exact R.member hi hj hij (h hu) (h hv)
  exact he hu

lemma positive_rat {n : ℕ} (hn : 0 < n) : (n:ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn

variable (P) {n : ℕ}
def scale (hn : 0 < n) : G ≃* G := P.stage.model.transport (Band.dilation (positive_rat hn))

def δ (hn : 0 < n) : Extension G ≃* Extension G := Dilation.lift (P.scale hn)

lemma log_scale (hn : 0 < n) (u : Extension G) :
    P.log (P.δ hn u) = Band.dilation (positive_rat hn) (P.log u) := by
  apply P.stage.exp.injective
  rw [P.exp_log]
  change P.stage.exp (Band.dilation (positive_rat hn) (P.log u)) = _
  rfl

lemma scale_preserves (hn : 0 < n) (hu : ord i (P.log u)) : ord i (P.log (P.δ hn u)) := by
  rw [P.log_scale]
  exact (graded D (n:ℚ)).lower hu

lemma scale_back (hn : 0 < n) (hu : ord i (P.log u)) :
    ord i (P.log ((P.δ hn).symm u)) := by
  have h : P.log ((P.δ hn).symm u) = scaling (n:ℚ)⁻¹ (P.log u) := by
    have e := P.log_scale hn ((P.δ hn).symm u)
    rw [MulEquiv.apply_symm_apply] at e
    exact (scaling_inverse (positive_rat hn) _).symm.trans (congrArg (scaling _) e.symm)
  rw [h]
  exact (graded D (n:ℚ)⁻¹).lower hu

lemma scale_F (hn : 0 < n) : P.δ hn u ∈ P.F m ↔ u ∈ P.F m := by
  constructor
  · intro hu
    have h := preserve_F (P:=P) (R:=P) (P.δ hn).symm.toMonoidHom
      (fun {_ _} => P.scale_back hn) hu
    exact (show (P.δ hn).symm (P.δ hn u) = u from (P.δ hn).symm_apply_apply u) ▸ h
  · exact preserve_F (P:=P) (R:=P) (P.δ hn).toMonoidHom (fun {_ _} => P.scale_preserves hn)

variable {P}

namespace Morphism
variable (f : Morphism P R)

def groupMap := P.stage.map R.stage f.lie
def push := extend f.groupMap

lemma log_push (u : Extension G) : R.log (f.push u) = f.lie (P.log u) :=
  R.stage.exp.symm_apply_apply _

lemma push_F (hu : u ∈ P.F m) : f.push u ∈ R.F m :=
  preserve_F (P:=P) (R:=R) f.push (by
    intro i v hv
    rw [f.log_push]
    exact f.preserves hv) hu

lemma push_kernel (hu : u.x = 1) : (f.push u).x = 1 := by
  change f.groupMap u.x = 1
  rw [hu,map_one]

lemma scale_lie (hn : 0 < n) (x : D.Slice a N ha) :
    f.lie (Band.dilation (positive_rat hn) x) = Band.dilation (positive_rat hn) (f.lie x) := by
  induction x using hom_induction P.pos with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | single i hi x hx =>
    rw [dilation_pure _ hx,dilation_pure _ (f.homogeneous hx),map_smul]

lemma scale_natural (hn : 0 < n) (u : Extension G) :
    f.push (P.δ hn u) = R.δ hn (f.push u) := by
  have hg : f.groupMap ∘ (P.scale hn).toMonoidHom =
      (R.scale hn).toMonoidHom ∘ f.groupMap := by
    funext g
    obtain ⟨x,rfl⟩ := P.stage.exp.surjective g
    change R.stage.exp (f.lie (P.stage.exp.symm
      (P.stage.exp (Band.dilation (positive_rat hn) (P.stage.exp.symm (P.stage.exp x)))))) =
      R.stage.exp (Band.dilation (positive_rat hn) (R.stage.exp.symm
        (R.stage.exp (f.lie (P.stage.exp.symm (P.stage.exp x))))))
    rw [P.stage.exp.symm_apply_apply,P.stage.exp.symm_apply_apply,
      R.stage.exp.symm_apply_apply, f.scale_lie hn]
  obtain ⟨w,rfl⟩ := encode_surjective G u
  change extend f.groupMap (extend (P.scale hn).toMonoidHom (encode G w)) =
    extend (R.scale hn).toMonoidHom (extend f.groupMap (encode G w))
  rw [← encode_map,← encode_map,← encode_map,← encode_map,
    FreeGroup.map.comp,FreeGroup.map.comp,hg]

end Morphism
end HaefligerThurston.Hopf.Positive
