import FourierCenterCluster
/-!
# The central differential rows over the same strided high cloud

Changing coefficients by the central injection preserves the exact
count and the degree. At the initial stage this gives the corresponding
transport to the whole Fourier group.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Center
open Smooth Prefix Prefix.Graded Prefix.Torus Wall Wall.Tuples Finset
open HaefligerThurston.Refinement.Tuples
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n m N p k j r l : ℕ}

lemma sent_item {I A G : Type} [Monoid A] [Monoid G]
    {U : Test I A} {V : Test I G} {d : I → ℕ} {z : I →₀ Normal A}
    (f : A →* G)
    (labels : ∀ i, U.label j i → V.label k i)
    (cloud : ∀ W, U.cloud.good j W → V.cloud.good k (f '' W))
    (h : U.item d j r z) : V.item d k r ((push f).send z) := by
  obtain ⟨i,a,l,hi,⟨W,hW,w,hw,hv,rfl⟩,he,rfl⟩ := h
  rw [Wall.Map.send,Wall.diag_single]
  refine ⟨i,induced f (simplex w),l,labels _ hi,⟨_,cloud W hW,?_⟩,he,rfl⟩
  rw [induced_simplex]
  refine ⟨_,by rw [List.length_map,hw],?_,rfl⟩
  intro c hc
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
  exact ⟨_,hv _ hb,rfl⟩

namespace Plan
variable (s : Schedule ι H N) (p : ℕ) (e : m≤N)
  (b : Layer ι H m) (hb : b.Valid (stages ι H m))

def atLevel (m k : ℕ) :=
  choice s m (level ι N p k) (s.nn (level ι N p k))

def test (hb : b.Valid (stages ι H m)) : Test b.index (F ι H m) where
  cloud := cluster s p e
  label k i := (b.test (atLevel s p m k)).label 0 i
  weaken {k j i} v hi :=
    rename s b hb _ _ (level_mono ι N p v) (by
      rw [amount_zero,amount_zero];exact s.bound_mono (level_mono ι N p v)) hi

include hb

lemma rooted (k : ℕ) : (test s p e b hb).label k b.base.at0 :=
  hb.rooted (atLevel s p m k) 0

lemma send_cloud (h : axisCost ι H m * amount (s.bound (level ι N p k)) r ≤
      s.bound (level ι N p (k+1))) {U : Set b.space}
    (a : (b.test (atLevel s p m k)).cloud.good r U) :
    (cluster s p e).good (k+1) (inject b '' U) := by
  apply (good_iff s p e _ _).mpr
  constructor
  · rintro _ ⟨z,hz,rfl⟩
    exact (support_iff b z).mpr (read_support s b hb _ a z hz)
  intro u
  have he := level_mono ι N p (Nat.le_succ k)
  have ht := s.live_mono he u
  rw [atLevel,on s m _ ht] at a
  apply larger_set _ s.pos.le (s.rad_mono he) h
  rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩
  exact read_vertex b hb s.pos _ a z hz w hw

lemma send_label (h : amount (s.bound (level ι N p k)) r ≤ s.bound (level ι N p (k+1)))
    (i : b.index) (a : (b.test (atLevel s p m k)).label r i) :
    (test s p e b hb).label (k+1) i :=
  rename s b hb _ _ (level_mono ι N p (Nat.le_succ k))
    (h.trans_eq (amount_zero _).symm) a

lemma send_at (h : axisCost ι H m * amount (s.bound (level ι N p k)) r ≤
      s.bound (level ι N p (k+1))) {z : b.index →₀ Normal b.space}
    (a : (b.test (atLevel s p m k)).item b.size r l z) :
    (test s p e b hb).item b.size (k+1) l ((push (inject b)).send z) := by
  have he := (le_mul_of_one_le_left (amount_nn (s.nn (level ι N p k)) r)
    (axis_one ι H m)).trans h
  exact sent_item (inject b) (send_label s p e b hb he)
    (fun _ => send_cloud s p e b hb h) a

theorem rows :
    (test s p e b hb).rows (b.mat.change (push (inject b))) (p+1) (Test.rowFactor (p+1)) := by
  intro k i hi h
  have d := hb.rows (atLevel s p m k) (p+1) 0 i hi h
  exact d.change (push (inject b)).send
    (fun _ => send_at s p e b hb (k:=k) (r:=1) (paid s p k e).row)

end Plan
end HaefligerThurston.Fourier.Center
