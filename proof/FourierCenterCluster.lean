import FourierCenterStride
/-!
# One strided vertex cluster at every formal precision

Only the active precision changes between levels of the central
extension. The outlier exponent, clocks, symmetry and stride agree.
At the top level the vertex cloud is exactly the original Fourier
formal cluster sampled at the designated stride.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Center
open Smooth Prefix Prefix.Graded Prefix.Torus Wall.Tuples Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n m N p k j : ℕ}
  {t L M h g R B : ℝ}

lemma loss_le (ι : Type) [Fintype ι] (hl : 1≤L) (e : L≤M) : loss ι L ≤ loss ι M := by
  have hm := hl.trans e
  unfold loss number Torus.slope
  gcongr

lemma nominal_le (H : Radius) (e : m≤N) : nominal H.val (m+2) ≤ nominal H.val (N+2) :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right (Nat.add_le_add_right e _) _))
    (zero_le_one.trans H.property)

omit [DecidableEq ι] in
lemma larger {x y : F ι H m} (a : Stage.PairBound N t h R x y)
    (ht : 0≤t) (e : h≤g) (v : R≤B) : Stage.PairBound N t g B x y :=
  ⟨fun i l hl => widen_cut ht v e (a.left i l hl),
    fun i l hl => widen_cut ht v e (a.right i l hl),
    a.near.mono (mul_le_mul_of_nonneg_left v (pow_nonneg ht _))⟩

omit [DecidableEq ι] in
lemma larger_set {U : Set (F ι H m)} {S : Set (Space ι)} (a : Grouped N t h R S U)
    (ht : 0≤t) (e : h≤g) (v : R≤B) : Grouped N t g B S U := by
  intro x hx y hy
  obtain ⟨u,w,d⟩ := a x hx y hy
  exact ⟨u,w,larger d ht e v⟩

namespace Plan
variable (s : Schedule ι H N) {x y z w : F ι H m}

lemma ready (e : m≤N) (u : s.Live k) :
    Stage.ready ι m H.val s.t (s.bound k+s.bound k^shortExp ι N) := by
  have a := s.ready u
  have hh := nom_one H.property (show 2 ≤ m+2 by omega)
  have hl := loss_le ι hh (nominal_le H e)
  have hk := (basic ι (zero_le_one.trans hh)).1
  have hN := hk.trans hl
  have hn := s.nn k
  have ht := s.pos
  unfold Stage.ready Stage.size at *
  apply le_trans _ a
  gcongr

structure Accept (k : ℕ) (x y : F ι H m) : Prop where
  left : supported s.sym x
  right : supported s.sym y
  pair : s.Live k → Stage.PairBound (N+2) s.t (s.rad k) (s.bound k) x y

lemma one (k : ℕ) : Accept s k (1:F ι H m) 1 := by
  have h := Stage.Bound.one H ι m (N+2) s.pos.le (s.rad k) (s.nn k)
  refine ⟨supported_one _,supported_one _,fun _ => ⟨h,h,fun x => ?_⟩⟩
  rw [sub_self,norm_zero];exact mul_nonneg (pow_nonneg s.pos.le _) (s.nn k)

lemma weaken (e : k≤j) (a : Accept s k x y) : Accept s j x y :=
  ⟨a.left,a.right,fun hu => larger (a.pair (s.live_mono e hu))
    s.pos.le (s.rad_mono e) (s.bound_mono e)⟩

lemma mul (p : ℕ) (e : m≤N) (a : Accept s (level ι N p k) x y)
    (v : Accept s (level ι N p k) z w) :
    Accept s (level ι N p (k+1)) (x*z) (y*w) := by
  refine ⟨supported_mul a.left v.left,supported_mul a.right v.right,fun h => ?_⟩
  have en := level_mono ι N p (Nat.le_succ k)
  have hi := s.live_mono en h
  exact larger ((a.pair hi).mul e (v.pair hi) (s.range _) (ready s e hi))
    s.pos.le (s.rad_mono en) (paid s p k e).product

def cluster (p : ℕ) (e : m≤N) : Cluster (F ι H m) :=
  pairCluster (fun k => Accept s (level ι N p k)) (fun _ => one s _)
    (fun h a => weaken s (level_mono ι N p h) a) (fun a v => mul s p e a v)

lemma good_iff (p : ℕ) (e : m≤N) (k : ℕ) (U : Set (F ι H m)) :
    (cluster s p e).good k U ↔
      (∀ x ∈ U, supported s.sym x) ∧
      (s.Live (level ι N p k) →
        Grouped (N+2) s.t (s.rad (level ι N p k)) (s.bound (level ι N p k)) s.sym U) := by
  constructor
  · intro a
    exact ⟨fun x hx => (a x hx x hx).left,fun h x hx y hy =>
      ⟨(a x hx y hy).left,(a x hx y hy).right,(a x hx y hy).pair h⟩⟩
  · rintro ⟨u,v⟩ x hx y hy
    exact ⟨u _ hx,u _ hy,fun h => (v h _ hx _ hy).2.2⟩

lemma top_iff (p k : ℕ) (U : Set (F ι H N)) :
    (cluster s p le_rfl).good k U ↔ s.formal.good (level ι N p k) U := by
  constructor
  · intro a x hx y hy
    have e := a x hx y hy
    exact ⟨e.left,e.right,e.pair⟩
  · intro a x hx y hy
    have e := a x hx y hy
    exact ⟨e.left,e.right,e.pair⟩

lemma on_set (p : ℕ) (e : m≤N) (k : ℕ) {U : Set (F ι H m)}
    (a : (cluster s p e).good k U) (hu : s.Live (level ι N p k)) :
    Grouped (N+2) s.t (s.rad (level ι N p k)) (s.bound (level ι N p k)) s.sym U :=
  ((good_iff s p e k U).mp a).2 hu

lemma support_set (p : ℕ) (e : m≤N) (k : ℕ) {U : Set (F ι H m)}
    (a : (cluster s p e).good k U) : ∀ x ∈ U, supported s.sym x :=
  ((good_iff s p e k U).mp a).1

end Plan
end HaefligerThurston.Fourier.Center
