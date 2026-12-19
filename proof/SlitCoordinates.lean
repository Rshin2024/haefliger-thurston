import SlitLinear
import ThinCompareAll

/-!
# The all-thin subgroup in ordinary product coordinates
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open Rapid Set Filter Metric Real ThinArray.Internal Placement.Linear
open ThinArray.Internal.Comparison (Trivial remove)
open Tail Tail.Bar

variable {I P E F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a : Weight I} {p : ℕ}

abbrev LocalGroup (I E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Germ (cofinite : Filter I) (Diff E)

def change (e : I → E ≃L[ℝ] F) : LocalGroup I E →* LocalGroup I F where
  toFun := Germ.map₂ (fun u : E ≃L[ℝ] F => ⇑(linearChange u))
    (e : Germ cofinite (E ≃L[ℝ] F))
  map_one' := by
    change germ (fun i => linearChange (e i) 1) = germ (1 : I → Diff F)
    exact congrArg germ (funext fun _ => map_one _)
  map_mul' x y := by
    induction x, y using Germ.inductionOn₂ with
    | _ x y =>
      change germ (fun i => linearChange (e i) (x i * y i)) =
        germ (fun i => linearChange (e i) (x i) * linearChange (e i) (y i))
      exact congrArg germ (funext fun _ => map_mul _ _ _)

lemma change_germ (e : I → E ≃L[ℝ] F) (x : I → Diff E) :
    change e (germ x) = germ (fun i => linearChange (e i) (x i)) := rfl

lemma change_back (e : I → E ≃L[ℝ] F) (x : LocalGroup I E) :
    change (fun i => (e i).symm) (change e x) = x := by
  induction x using Germ.inductionOn with
  | _ x =>
    change germ (fun i => linearChange (e i).symm (linearChange (e i) (x i))) = germ x
    exact congrArg germ (funext fun _ => linear_cancel _ _)

lemma change_inj (e : I → E ≃L[ℝ] F) : Function.Injective (change e) :=
  Function.LeftInverse.injective (change_back e)

namespace Profile

lemma central_member (x : tails a (ℝ × P) Trivial) :
    ∃ y : Central a P, y.val.val = change (fun _ => remove (ℝ × P)) x.val := by
  obtain ⟨v,rfl⟩ := project_surjective a _ _ x
  obtain ⟨w,hw⟩ := arrays_iff.mp v.property
  obtain ⟨R,hr,hR⟩ := hw.supports
  let e := remove (ℝ × P)
  let u := fun i => linearChange e (v.val i)
  have hd : Both w.val u := Placement.vary_both (fun _ => e) w.nonneg hw.decay
    (Moderate.const _ (norm_nonneg _)) (Moderate.const _ (norm_nonneg _))
  have h₀ (i) : Fixes (closedBall 0 (exp (-w.val i)*R)) (u i) :=
    fixes_linear e (hR i) (fun _ h => h.1)
  have hu : Over w u := by
    refine ⟨hd,R,hr,fun i => fixes_le (h₀ i) ?_⟩
    intro z hz
    rw [mem_closedBall_zero_iff,Prod.norm_def] at hz
    exact box_iff.mpr ⟨le_of_max_le_left hz,(le_of_max_le_right hz).trans
      (mul_le_of_le_one_left hr (exp_le_one_iff.mpr (neg_nonpos.mpr (w.nonneg i))))⟩
  have he : (core I P).Held w.val u :=
    ⟨R,hr,Eventually.of_forall fun i z hz => h₀ i z (fun h =>
      hz (mem_closedBall_zero_iff.mpr ((norm_snd_le z).trans (mem_closedBall_zero_iff.mp h))))⟩
  exact ⟨⟨project a ⟨_,w,hu⟩,he.mem (w:=w) rfl⟩,rfl⟩

def enter (a : Weight I) (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] : tails a (ℝ × P) Trivial →* Central a P where
  toFun x := (central_member x).choose
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    exact (central_member _).choose_spec.trans (map_one (change _))
  map_mul' x y := by
    apply Subtype.ext
    apply Subtype.ext
    change (central_member (x*y)).choose.val.val =
      (central_member x).choose.val.val * (central_member y).choose.val.val
    rw [(central_member _).choose_spec,(central_member _).choose_spec,(central_member _).choose_spec]
    exact map_mul _ _ _

lemma enter_eq (x : tails a (ℝ × P) Trivial) :
    (enter a P x).val.val = change (fun _ => remove (ℝ × P)) x.val :=
  (central_member x).choose_spec

lemma enter_surjective : Function.Surjective (enter a P) := by
  intro x
  obtain ⟨w,hw,R,hr,hR⟩ := central_ball x
  let e := (remove (ℝ × P)).symm
  let u := fun i => linearChange e ((agent x.val).val i)
  have hd : Both w.val u := Placement.vary_both (fun _ => e) w.nonneg hw.decay
    (Moderate.const _ (norm_nonneg _)) (Moderate.const _ (norm_nonneg _))
  have hu : Over w u := by
    apply over_eventual hd hr
    filter_upwards [hR] with i hi
    apply fixes_linear e hi
    intro z hz
    refine box_iff.mpr ⟨mem_closedBall_zero_iff.mp hz,?_⟩
    change ‖(default:Trivial)‖ ≤ R
    rw [Subsingleton.elim (default:Trivial) 0,norm_zero]
    exact hr
  refine ⟨project a ⟨_,w,hu⟩,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  rw [enter_eq]
  exact (change_back (fun _ => e) (germ (agent x.val).val)).trans (agent_germ _)

def coreEquiv (a : Weight I) (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] : tails a (ℝ × P) Trivial ≃* Central a P :=
  MulEquiv.ofBijective (enter a P) ⟨fun x y h => by
    apply Subtype.ext
    apply change_inj (fun _ => remove (ℝ × P))
    rw [← enter_eq,← enter_eq,h],enter_surjective⟩

theorem core_lower (h : Lower a (ℝ × P) Trivial p) : Vanishes (Central a P) p :=
  transfer_vanishing (coreEquiv _ _) (vanishes_of_simultaneous h)

theorem lower (A : Profile I P) (hA : A.Admissible)
    (h : ∀ b : Weight I, Lower b (ℝ × P) Trivial p) (a : Weight I) :
    Vanishes (A.group a) p :=
  from_central hA.realized (fun i => core_lower (h i)) a

theorem core_bijective (A : Profile I P) (hA : A.Admissible) (hp : 0 < p)
    (h : ∀ b : Weight I, Lower b (ℝ × P) Trivial p) (a : Weight I) :
    Function.Bijective (rmap (A.includeCore a) p) :=
  ⟨A.core_injective (core_realized _ _) hp (fun i => core_lower (h i)),
    core_onto hA.realized hp (A.lower hA h)⟩

theorem core_bijective_two (A : Profile I P) (hA : A.Admissible) (a : Weight I) :
    Function.Bijective (rmap (A.includeCore a) 2) :=
  A.core_bijective hA (by decide) (fun i => ThinArray.below_two i _ _) a

end Profile
end HaefligerThurston.ThinArray.Slit
