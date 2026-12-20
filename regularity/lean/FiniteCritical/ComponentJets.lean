import FiniteCritical.ControlBounds
import Mathlib.Topology.UnitInterval

/-!
# Families continuous in the spatial jets through a finite order

Continuity here is joint in the auxiliary parameter and the spatial
variable. No derivative in the auxiliary parameter is imposed. The
ordered partition formula needs only jets up to the stated order.
-/

noncomputable section
namespace Critical.Component

open scoped ContDiff

variable {T U E F G : Type} [TopologicalSpace T] [TopologicalSpace U]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n r : ℕ}

def Joint (f : T → E → F) (n : ℕ) : Prop :=
  Continuous (fun x : T × E => iteratedFDeriv ℝ n (f x.1) x.2)

structure Jets (r : ℕ) (f : T → E → F) : Prop where
  regular : ∀ t, ContDiff ℝ r (f t)
  joint : ∀ k ≤ r, Joint f k

theorem joint_comp {g : T → F → G} {f : T → E → F}
    (hf : ∀ t, ContDiff ℝ n (f t)) (hg : ∀ t x, ContDiffAt ℝ n (g t) (f t x))
    (u : ∀ k ≤ n, Joint f k)
    (v : ∀ k ≤ n, Continuous (fun x : T × E => iteratedFDeriv ℝ k (g x.1) (f x.1 x.2))) :
    Joint (fun t => g t ∘ f t) n := by
  have e (x : T × E) := iteratedFDeriv_comp (hg x.1 x.2)
    ((hf x.1).contDiffAt (x:=x.2)) (show (n:ℕ∞ω) ≤ n by rfl)
  unfold Joint
  simp_rw [e,FormalMultilinearSeries.taylorComp]
  apply continuous_finsetSum
  intro c _
  have hp : Continuous (fun x : T × E => fun i => iteratedFDeriv ℝ (c.partSize i) (f x.1) x.2) :=
    continuous_pi fun i => u _ (c.partSize_le i)
  exact (c.compAlongOrderedFinpartitionL ℝ E F G).continuous_uncurry_of_multilinear.comp
    ((v _ c.length_le).prodMk hp)

namespace Jets

variable {f g : T → E → F}

theorem value (h : Jets r f) : Continuous (Function.uncurry f) :=
  (continuousMultilinearCurryFin0 ℝ E F).continuous.comp (h.joint 0 (Nat.zero_le _))

theorem lower (h : Jets r f) (hn : n ≤ r) : Jets n f :=
  ⟨fun t => Calculus.lower (h.regular t) hn, fun k hk => h.joint k (hk.trans hn)⟩

theorem precomp (h : Jets r f) {p : U → T} (hp : Continuous p) : Jets r (f ∘ p) :=
  ⟨fun _ => h.regular _,fun k hk =>
    (h.joint k hk).comp ((hp.comp continuous_fst).prodMk continuous_snd)⟩

theorem const {u : E → F} (hu : ContDiff ℝ r u) : Jets r (fun _ : T => u) :=
  ⟨fun _ => hu,fun k hk =>
    (hu.continuous_iteratedFDeriv (m:=k) (by exact_mod_cast hk)).comp continuous_snd⟩

theorem comp {g : T → F → G} (k : Jets r g) (h : Jets r f) :
    Jets r (fun t => g t ∘ f t) := by
  refine ⟨fun t => (k.regular t).comp (h.regular t),?_⟩
  intro n hn
  exact joint_comp (h.lower hn).regular (fun t _ => ((k.lower hn).regular t).contDiffAt)
    (h.lower hn).joint (fun i hi => ((k.lower hn).joint i hi).comp
      ((continuous_fst (X:=T) (Y:=E)).prodMk h.value))

theorem add (h : Jets r f) (k : Jets r g) : Jets r (fun t => f t + g t) := by
  refine ⟨fun t => (h.regular t).add (k.regular t),?_⟩
  intro n hn
  unfold Joint
  simp_rw [iteratedFDeriv_add ((h.lower hn).regular _) ((k.lower hn).regular _),Pi.add_apply]
  exact (h.joint n hn).add (k.joint n hn)

theorem smul (h : Jets r f) {s : T → ℝ} (hs : Continuous s) :
    Jets r (fun t => s t • f t) := by
  refine ⟨fun t => (h.regular t).const_smul _,?_⟩
  intro n hn
  unfold Joint
  simp_rw [iteratedFDeriv_const_smul_apply ((h.lower hn).regular _).contDiffAt]
  exact (hs.comp continuous_fst).smul (h.joint n hn)

theorem sub (h : Jets r f) (k : Jets r g) : Jets r (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg,neg_one_smul] using h.add
    (k.smul (continuous_const (y := (-1:ℝ))))

theorem apply_local (h : Jets r f) {u : F → G}
    (hu : ∀ t x, ContDiffAt ℝ ∞ u (f t x)) : Jets r (fun t => u ∘ f t) := by
  refine ⟨fun t => contDiff_iff_contDiffAt.mpr (fun x =>
    ((hu t x).of_le (by simp)).comp x ((h.regular t).contDiffAt)),?_⟩
  intro n hn
  apply joint_comp (g:=fun _ => u) (h.lower hn).regular
    (fun t x => (hu t x).of_le (by simp)) (h.lower hn).joint
  intro k _
  rw [continuous_iff_continuousAt]
  exact fun x => ((hu x.1 x.2).continuousAt_iteratedFDeriv (k:=k) (by simp)).comp
    (f:=Function.uncurry f) h.value.continuousAt

theorem derivative (h : Jets (r+1) f) : Jets r (fun t => fderiv ℝ (f t)) := by
  refine ⟨fun t => (h.regular t).fderiv_right (by simp),?_⟩
  intro n hn
  have g := h.joint (n+1) (Nat.succ_le_succ hn)
  unfold Joint at g ⊢
  simp_rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply] at g
  have v := (continuousMultilinearCurryRightEquiv' ℝ n E F).continuous.comp g
  simpa only [Function.comp_def,LinearIsometryEquiv.apply_symm_apply] using v

end Jets
end Critical.Component
