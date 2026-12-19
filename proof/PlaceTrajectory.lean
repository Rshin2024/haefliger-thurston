import PlacePrism
import PlaceJourney

/-!
# Families of smooth tracks on the product and their ordinary prisms

The time variable may be an additional passive variable with a jointly
rapid extension. A finite set of exceptional tracks needs only ordinary
joint smoothness and a uniform spatial support for each track.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear
open Rapid Shifts ThinArray AffinePlot Set Filter
open AffinePlot.Prism (time stamp point base liftFace)
open scoped ContDiff

variable {I E D P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {a : Weight I} {n m : ℕ}

lemma varying_mul {w : Witness a} {p q : I → Point n → Diff E}
    (h : Varying w p) (k : Varying w q) : Varying w (fun i t => p i t * q i t) := by
  obtain ⟨u,hu,h₁⟩ := h
  obtain ⟨v,hv,h₂⟩ := k
  have ha := hv.post (ContinuousLinearMap.inr ℝ (Param n) E)
  refine ⟨_,(hu.compose ha).add hv,?_⟩
  filter_upwards [h₁,h₂] with i hi hj
  intro t x
  have e : ((ContinuousLinearMap.inr ℝ (Param n) E ∘ v i) + (id : Param n × E → Param n × E)) (t.val,x) =
      (t.val,act (q i t) x) := by
    rw [Pi.add_apply,Function.comp_apply,hj]
    change ((0:Param n),q i t • x - x) + (t.val,x) = _
    simp [act]
  rw [Pi.add_apply,Function.comp_apply,e,hi,hj,move_mul]
  rfl

lemma translate_pull (g : Diff E) (σ : Plot E n) (v : Fin (m+1) → Point n) :
    (Stairs.transport g σ).pull v = Stairs.transport g (σ.pull v) := by
  apply Plot.ext
  intro t
  rw [Plot.pull_apply,Stairs.transport_apply,Stairs.transport_apply,Stairs.transport_apply,
    Plot.pull_apply,mul_inv_rev,mul_inv_rev,inv_inv]
  group

lemma translate_base (g : Diff E) :
    Stairs.transport g (Plot.constant (n:=n)) = Plot.constant := by
  apply Plot.ext
  intro t
  rw [Stairs.transport_apply,constant_value,mul_one,mul_inv_cancel]

def conjugate (g : Diff E) : Model.Map (ordinary E) (ordinary E) where
  f x := Stairs.transport g x
  based _ := translate_base _
  pull x _ := (translate_pull g x _).symm

def ordinaryTrack {g : Diff E} {p : ℝ → Diff E} {r : ℝ} (h : Isotopy g p r) :
    Track (conjugate g) where
  walk x v := Stairs.track h x v
  face x v i := Stairs.track_face h x v i
  side x i v := Stairs.track_side h x i v
  start x := Stairs.track_low h x
  finish x := Stairs.track_high h x

structure Trajectory (a : Weight I) (p : I → ℝ → Diff (D × P)) : Prop where
  start : ∀ i, p i 0 = 1
  ordinary : ∀ i, Regular univ (p i)
  rapid : ∃ (w : Witness a) (q : I → ℝ → Diff (D × P)) (R : ℝ),
    Joint w.val q ∧ 0 ≤ R ∧
      ∀ᶠ i in cofinite, p i = q i ∧ ∀ t, Fixes (box D P (w.val i) R) (p i t)

namespace Trajectory

variable {p : I → ℝ → Diff (D × P)} (h : Trajectory a p)

lemma finite {g : I → Diff (D × P)} {r : I → ℝ} (hp : ∀ i, Isotopy (g i) (p i) (r i))
    (he : ∀ᶠ i in cofinite, p i = fun _ => 1) : Trajectory a p := by
  refine ⟨fun i => (hp i).start _ le_rfl,fun i => ⟨r i,univ,isOpen_univ,subset_univ _,
    fun t _ => (hp i).inside t,fun _ _ => (hp i).forward.contDiffAt⟩,a.initial,
    (fun _ _ => 1),0,⟨1,Both.one _,fun _ _ _ => rfl⟩,le_rfl,?_⟩
  filter_upwards [he] with i hi
  rw [hi]
  exact ⟨rfl,fun _ _ _ => rfl⟩

lemma admissible (h : Trajectory a p) (v : Fin (m+1) → Mark n) (i : I) :
    Admits (fun t => p i (time v t)) :=
  ⟨_,(h.ordinary i).precomp (stamp v).contDiff (fun _ _ => mem_univ _),fun _ => rfl⟩

def walk (h : Trajectory a p) (σ : Plot (D × P) n) (i : I) (v : Fin (m+1) → Mark n) : Plot (D × P) m :=
  Plot.normalize _ (Stairs.admits_product (h.admissible v i) (σ.smooth.pull (base v)))

lemma walk_low (σ : Plot (D × P) n) (i : I) : h.walk σ i low = σ := by
  apply Eq.trans _ σ.normalized
  rw [walk,Plot.normalize_eq]
  refine ⟨1,?_⟩
  intro t
  change p i (time low t) * σ.val (point low t) = σ.val t * 1
  rw [Prism.time_low,Prism.point_low,h.start,mul_one,one_mul]

lemma walk_high (σ : Plot (D × P) n) (i : I) :
    h.walk σ i high = Stairs.transport (p i 1) σ := by
  rw [walk,Stairs.transport,Plot.normalize_eq]
  refine ⟨1,?_⟩
  intro t
  change p i (time high t) * σ.val (point high t) = p i 1 * σ.val t * 1
  rw [Prism.time_high,Prism.point_high,mul_one]

lemma walk_face (σ : Plot (D × P) n) (i : I) (v : Fin (m+2) → Mark n) (j : Fin (m+2)) :
    (h.walk σ i v).face j = h.walk σ i (v ∘ j.succAbove) := by
  rw [Plot.face,walk,walk,Plot.normalize_pull,Plot.normalize_eq]
  refine ⟨1,?_⟩
  intro t
  change p i (time v _) * σ.val (point v _) = _ * 1
  rw [mul_one,Prism.time_face,Prism.point_face]
  rfl

lemma walk_side (σ : Plot (D × P) (n+1)) (i : I) (j : Fin (n+2)) (v : Fin (m+1) → Mark n) :
    h.walk (σ.face j) i v = h.walk σ i (liftFace j ∘ v) := by
  rw [walk,walk,Plot.normalize_eq]
  refine ⟨(σ.val (facePoints j (Fin.last n)))⁻¹,?_⟩
  intro t
  change p i (time v t) * (σ.face j).val (point v t) =
    p i (time (liftFace j ∘ v) t) * σ.val (point (liftFace j ∘ v) t) * _
  rw [Plot.face,Plot.pull_apply,Prism.lifted_point,Prism.lifted_time,mul_assoc]

end Trajectory
end HaefligerThurston.Placement.Linear
