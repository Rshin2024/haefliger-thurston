import Pair.MxActors
import Pair.MxBand
import Pair.MxFeaturesDefs
import Pair.FTotal
import Pair.WAnalytic

/-! The compact mark space and its right reindexing action. -/
noncomputable section
namespace HTPair.Mx
open Metric MeasureTheory
open scoped Topology

abbrev UnitRange := Set.Icc (0 : ℝ) 1

abbrev Space (d : Shape) {G : Type} (C : G → ℝ) :=
  (G → UnitRange) × (∀ g : G, G → closedBall (0 : Matrix d) (C g)) × (G → G → UnitRange)

variable {d : Shape} {G : Type} [Group G] {C : G → ℝ}

def act (g : G) (y : Space d C) : Space d C :=
  (fun h => y.1 (h*g), fun i h => y.2.1 i (h*g), fun i j => y.2.2 (i*g) (j*g))

def field (g : G) (y : Space d C) : Matrix d := (y.2.1 g 1).val

def bump (g : G) : C(Space d C,ℝ) :=
  ⟨fun y => (y.1 g).val, by fun_prop⟩

def close (g h : G) : C(Space d C,ℝ) :=
  ⟨fun y => (y.2.2 g h).val, by fun_prop⟩

theorem act_cont (g : G) : Continuous (act (d := d) (C := C) g) := by
  unfold act
  fun_prop

theorem field_cont (g : G) : Continuous (field (d := d) (C := C) g) := by
  unfold field
  fun_prop

theorem act_one (y : Space d C) : act 1 y = y := by simp [act]
theorem act_mul (g h : G) (y : Space d C) : act (g*h) y = act g (act h y) := by
  simp [act, mul_assoc]

omit [Group G] in
theorem bump_bound (g : G) (y : Space d C) : |bump g y| ≤ 1 := by
  exact (abs_of_nonneg (y.1 g).property.1).trans_le (y.1 g).property.2

omit [Group G] in
theorem close_bound (g h : G) (y : Space d C) : 0 ≤ close g h y ∧ close g h y ≤ 1 :=
  (y.2.2 g h).property

theorem bump_shift (g h : G) (y : Space d C) : bump g (act h y) = bump (g*h) y := rfl

theorem close_shift (g h j : G) (y : Space d C) :
    close g h (act j y) = close (g*j) (h*j) y := rfl

theorem field_shift (g h : G) (y : Space d C) :
    field g (act h y) = (y.2.1 g h).val := by simp [field, act]

theorem ext {x y : Space d C}
    (hB : ∀ g, bump g x = bump g y)
    (hA : ∀ g h, field g (act h x) = field g (act h y))
    (hE : ∀ g h, close g h x = close g h y) : x = y := by
  refine Prod.ext (funext fun g => Subtype.ext (hB g)) (Prod.ext ?_ ?_)
  · exact funext fun g => funext fun h => Subtype.ext (by simpa only [field_shift] using hA g h)
  · exact funext fun g => funext fun h => Subtype.ext (hE g h)

def spatial (J : ℕ) (f : Fin J → G) (y : Space d C) : OldFeatures d J :=
  (fun i => bump (f i) y,
   fun ij => field (f ij.1) (act (f ij.2) y),
   fun ij => (field (f ij.1) (act (f ij.2) y)).det,
   fun ij => close (f ij.1) (f ij.2) y)

def tuple (J : ℕ) (f : Fin J → G) (y : Space d C × Freq d) : Features d J :=
  (y.2, spatial J f y.1)

theorem tuple_compat : FeatureCompat (tuple (d := d) (C := C)) :=
  fun _ _ _ _ _ => rfl

theorem tuple_cont (J : ℕ) (f : Fin J → G) : Continuous (tuple (d := d) (C := C) J f) := by
  refine continuous_snd.prodMk (Continuous.comp (g := spatial J f) ?_ continuous_fst)
  unfold spatial
  exact (continuous_pi fun i => (bump (f i)).continuous).prodMk
    ((continuous_pi fun ij : Fin J × Fin J => (field_cont (f ij.1)).comp (act_cont (f ij.2))).prodMk
      ((continuous_pi fun ij : Fin J × Fin J => ContinuousLinearMap.continuous_det.comp ((field_cont (f ij.1)).comp (act_cont (f ij.2)))).prodMk
        (continuous_pi fun ij : Fin J × Fin J => (close (f ij.1) (f ij.2)).continuous)))

theorem tuple_sep (x y : Space d C × Freq d) (hne : x ≠ y) :
    ∃ (J : ℕ) (f : Fin J → G), tuple J f x ≠ tuple J f y := by
  by_contra h
  push Not at h
  apply hne
  refine Prod.ext ?_ (congrArg Prod.fst (h 1 (fun _ => 1)))
  refine ext ?_ ?_ ?_
  · intro g
    exact congrArg (fun z : Features d 2 => z.2.1 0) (h 2 (fun _ => g))
  · intro g j
    exact congrArg (fun z : Features d 2 => z.2.2.1 (0, 1)) (h 2 ![g,j])
  · intro g j
    exact congrArg (fun z : Features d 2 => z.2.2.2.2 (0, 1)) (h 2 ![g,j])

variable {x : E d} {r β amp L : ℝ}
    (w : WAnalytic x r β amp L) (a : G →* Maps d)
    (hC : ∀ g m z, ‖fderiv ℝ (a g m : E d → E d) z‖ ≤ C g)

def sample (m k : ℕ) (z : E d) : Space d C :=
  (fun g => ⟨(w.G m).total (a g m z), (w.data m).total_nonneg _, (w.data m).total_le _⟩,
   fun g h => ⟨fderiv ℝ (a g m : E d → E d) (a h m z), by
     rw [mem_closedBall, dist_zero_right]
     exact hC g m _⟩,
   fun g h => ⟨near (w.N m) k (a g m z) (a h m z),
     near_nonneg _ _ _ _, near_le_one _ _ _ _⟩)

theorem bump_sample (g : G) (m k : ℕ) (z : E d) :
    bump g (sample w a hC m k z) = (w.G m).total (a g m z) := rfl

theorem close_sample (g h : G) (m k : ℕ) (z : E d) :
    close g h (sample w a hC m k z) = near (w.N m) k (a g m z) (a h m z) := rfl

theorem field_sample (g : G) (m k : ℕ) (z : E d) :
    field g (sample w a hC m k z) = fderiv ℝ (a g m : E d → E d) z := by
  change fderiv ℝ (a g m : E d → E d) (a 1 m z) = _
  rw [map_one]
  rfl

theorem act_sample (g : G) (m k : ℕ) (z : E d) :
    act g (sample w a hC m k z) = sample w a hC m k (a g m z) := by
  refine ext ?_ ?_ ?_
  · intro h
    rw [bump_shift, bump_sample, bump_sample, map_mul]
    rfl
  · intro i h
    rw [field_shift, field_shift]
    change fderiv ℝ (a i m : E d → E d) (a (h*g) m z) =
      fderiv ℝ (a i m : E d → E d) (a h m (a g m z))
    rw [map_mul]
    rfl
  · intro i h
    rw [close_shift, close_sample, close_sample, map_mul, map_mul]
    rfl

theorem tuple_sample (J : ℕ) (f : Fin J → G) (m k : ℕ) (z : E d) (q : Freq d) :
    tuple J f (sample w a hC m k z,q) = features (w.G m) (fun i => a (f i) m) k z q := by
  simp only [tuple, spatial, features, oldFeatures, jac, bump_sample, act_sample, field_sample, close_sample]

theorem sample_cont (ha : ∀ g, uniformD (a g)) (m k : ℕ) :
    Continuous (sample w a hC m k) := by
  unfold sample
  refine Continuous.prodMk (continuous_pi fun g => ?_)
    (Continuous.prodMk (continuous_pi fun g => continuous_pi fun h => ?_)
      (continuous_pi fun g => continuous_pi fun h => ?_))
  · exact ((w.data m).total_cont.comp (actor_cont (ha g) m)).subtype_mk _
  · exact ((actor_cont_diff (ha g) m).comp (actor_cont (ha h) m)).subtype_mk _
  · apply Continuous.subtype_mk
    unfold near
    exact continuous_const.max (continuous_const.sub
      ((continuous_const.mul ((actor_cont (ha g) m).dist (actor_cont (ha h) m))).div_const _))

end HTPair.Mx
