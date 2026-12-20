import SlitCoordinates
import PlaceInitialLinear

/-!
# Uniform linear charts on the ambient group of noncompact germs
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open Rapid Filter Real Set Metric
open Placement.Linear.Initial (pre post)
open ThinArray.Internal (moderate_smaller)

variable {I E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a : Weight I} {w : Witness a} {x : I → Equiv.Perm E}

structure Coordinates (I E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  e : I → E ≃L[ℝ] F
  C : ℝ
  positive : 0 < C
  forward : ∀ i, ‖(e i).toContinuousLinearMap‖ ≤ C
  backward : ∀ i, ‖(e i).symm.toContinuousLinearMap‖ ≤ C

namespace Coordinates

variable (B : Coordinates I E F)

def rev : Coordinates I F E := ⟨fun i => (B.e i).symm,B.C,B.positive,B.backward,B.forward⟩

lemma norm (i : I) (z : E) : ‖B.e i z‖ ≤ B.C * ‖z‖ :=
  ((B.e i).toContinuousLinearMap.le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (B.forward i) (norm_nonneg _))

lemma distance (i : I) (z y : E) : dist (B.e i z) (B.e i y) ≤ B.C * dist z y := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact B.norm i _

def send (i : I) (g : Equiv.Perm E) : Equiv.Perm F :=
  (B.e i).symm.toEquiv.trans (g.trans (B.e i).toEquiv)

lemma send_apply (i : I) (g : Equiv.Perm E) (y : F) :
    B.send i g y = B.e i (g ((B.e i).symm y)) := rfl

def convert (x : I → Equiv.Perm E) := fun i => B.send i (x i)

lemma field (h : Field w (drift x)) : Field w (drift (B.convert x)) := by
  let L := fun i => (B.e i).toContinuousLinearMap
  let K := fun i => (B.e i).symm.toContinuousLinearMap
  have hl : Moderate w.val (fun i => ‖L i‖) :=
    moderate_smaller (Moderate.const _ B.positive.le) (fun _ => norm_nonneg _) B.forward
  have hk : Moderate w.val (fun i => ‖K i‖) :=
    moderate_smaller (Moderate.const _ B.positive.le) (fun _ => norm_nonneg _) B.backward
  have e : drift (B.convert x) = fun i => L i ∘ (drift x i ∘ K i) := by
    funext i y
    change B.e i (x i ((B.e i).symm y)) - y =
      B.e i (x i ((B.e i).symm y) - (B.e i).symm y)
    rw [map_sub,ContinuousLinearEquiv.apply_symm_apply]
  rw [e]
  exact post (pre h K hk) L hl

lemma fast (h : Fast w x) : Fast w (B.convert x) := ⟨B.field h.1,B.field h.2⟩

def raw :
    Germ (cofinite : Filter I) (Equiv.Perm E) →* Germ (cofinite : Filter I) (Equiv.Perm F) where
  toFun := Germ.map₂ B.send ((id : I → I) : Germ cofinite I)
  map_one' := by
    change germ (B.convert 1) = germ (1:I → Equiv.Perm F)
    apply congrArg germ
    funext i
    exact Equiv.ext ((B.e i).apply_symm_apply)
  map_mul' x y := by
    induction x, y using Germ.inductionOn₂ with
    | _ x y =>
      change germ (B.convert (x*y)) = germ (B.convert x * B.convert y)
      apply congrArg germ
      funext i
      apply Equiv.ext
      intro z
      simp only [convert,Pi.mul_apply,Equiv.Perm.mul_apply,send_apply,
        ContinuousLinearEquiv.symm_apply_apply]

lemma raw_apply (x : I → Equiv.Perm E) : B.raw (germ x) = germ (B.convert x) := rfl

def maps (a : Weight I) : ambient a E →* ambient a F :=
  (B.raw.comp (ambient a E).subtype).codRestrict _ (fun g => by
    obtain ⟨w,x,hx,rfl⟩ := ambient_out g
    exact (B.fast hx).classOf.property)

lemma maps_apply (h : Fast w x) : B.maps a h.classOf = (B.fast h).classOf := rfl

lemma rev_maps (g : ambient a E) : B.rev.maps a (B.maps a g) = g := by
  obtain ⟨w,x,hx,rfl⟩ := ambient_out g
  rw [maps_apply,maps_apply,class_eq]
  refine Eventually.of_forall (fun i => Equiv.ext (fun z => ?_))
  change (B.e i).symm (B.e i (x i ((B.e i).symm (B.e i z)))) = x i z
  rw [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]

def equiv (a : Weight I) : ambient a E ≃* ambient a F where
  toFun := B.maps a
  invFun := B.rev.maps a
  left_inv := B.rev_maps
  right_inv := B.rev.rev_maps
  map_mul' := map_mul _

lemma fits {U : Region a E} {V : Region a F}
    (e : ∀ (w : Witness a) (R : ℝ), 0 ≤ R → ∃ S : ℝ, 0 ≤ S ∧ ∀ᶠ i in cofinite,
      MapsTo (B.e i) (U.zone w R i) (V.zone w S i)) :
    U.mark ≤ V.mark.comap (B.maps a) := by
  intro g hg
  obtain ⟨w,x,hx,⟨R,hr,hR⟩,rfl⟩ := Region.out hg
  change (B.fast hx).classOf ∈ V.mark
  obtain ⟨S,hs,hS⟩ := e w R hr
  apply (Region.mem (B.fast hx)).mpr
  refine ⟨w,S,hs,?_⟩
  filter_upwards [hR,hS] with i hi hj
  intro z hz
  have hn : (B.e i).symm z ∉ U.zone w R i := fun hu =>
    hz ((B.e i).apply_symm_apply z ▸ hj hu)
  exact (congrArg (B.e i) (hi _ hn)).trans ((B.e i).apply_symm_apply z)

end Coordinates
end HaefligerThurston.ThinArray.Slit
