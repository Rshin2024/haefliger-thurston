import FourierCenterEquiv
/-!
# The initial stage at precision two

The entire group is the top additive layer. Its lifted matrix, mark
and contraction use only the chosen block and the nominal parameters.
The estimates use precisely the same strided cluster as every later
extension. An internal balanced contraction costs one outer level.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Center
open Smooth Prefix Prefix.Graded Prefix.Torus Wall Wall.Tuples Finset
open HaefligerThurston.Refinement.Tuples
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {N k j l : ℕ}

def initialMatrix (b : Layer ι H 0) : Matrix (shape (F ι H 0)) b.size :=
  b.mat.change (push (inject b))

def initialMark (b : Layer ι H 0) : Mark (initialMatrix b) :=
  b.base.along (b.mat.changed (push (inject b)))

def initialCon (b : Layer ι H 0) : Contraction (initialMark b) :=
  Change.contract (initial b) b.con

lemma initial_back (b : Layer ι H 0) (x : F ι H 0) :
    inject b ((initial b).symm x) = x := (initial b).apply_symm_apply _

namespace Plan
variable (s : Schedule ι H N) (p : ℕ) (b : Layer ι H 0)
  (hb : b.Valid (stages ι H 0))

lemma initial_top {x y : F ι H 0} (a : Accept s k x y) (e : s.Live k) :
    NearTop b (N+2) s.t (s.rad k) (s.bound k) s.sym
      ((initial b).symm x) ((initial b).symm y) := by
  have h : Stage.PairBound (N+2) s.t (s.rad k) (s.bound k)
      (inject b ((initial b).symm x)) (inject b ((initial b).symm y)) := by
    rw [initial_back,initial_back];exact a.pair e
  refine ⟨(support_iff b _).mp ?_,(support_iff b _).mp ?_,
    Stage.Last.label (x:=kernel b _) (y:=kernel b _) s.pos h⟩
  · rw [initial_back];exact a.left
  · rw [initial_back];exact a.right

include hb

lemma initial_write {U : Set (F ι H 0)}
    (u : (cluster s p (Nat.zero_le N)).good k U) :
    ∃ W, (b.test (atLevel s p 0 k)).cloud.good 0 W ∧
      ∀ x ∈ U, (initial b).symm x ∈ W := by
  let V := (initial b).symm '' U
  have e : ∃ W, (b.test (atLevel s p 0 k)).cloud.good 0 W ∧ V ⊆ W := by
    by_cases h : s.Live (level ι N p k)
    · rw [atLevel,on s _ _ h]
      apply write b hb s.pos _
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      rw [amount_zero]
      exact initial_top s b (u x hx y hy) h
    · rw [atLevel,off s _ _ h]
      apply unrestricted_write b hb
      rintro _ ⟨x,hx,rfl⟩
      apply (support_iff b _).mp
      rw [initial_back]
      exact (u x hx x hx).left
  obtain ⟨W,hW,he⟩ := e
  exact ⟨_,hW,fun x hx => he ⟨x,hx,rfl⟩⟩

lemma initial_item {z : b.index →₀ Normal (F ι H 0)}
    (a : (test s p (Nat.zero_le N) b hb).item b.size k j z) :
    (b.test (atLevel s p 0 k)).item b.size 0 j ((push (initial b).symm.toMonoidHom).send z) := by
  obtain ⟨i,x,l,h,⟨U,hU,w,hw,hg,rfl⟩,he,rfl⟩ := a
  obtain ⟨W,hW,hm⟩ := initial_write s p b hb hU
  rw [Wall.Map.send_single]
  refine ⟨i,induced (initial b).symm (simplex w),l,h,⟨W,hW,?_⟩,he,rfl⟩
  rw [induced_simplex]
  refine ⟨_,by rw [List.length_map,hw],?_,rfl⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact hm _ (hg x hx)

theorem initial_root : (test s p (Nat.zero_le N) b hb).rooted (initialMark b) :=
  rooted s p _ b hb

theorem initial_rows :
    (test s p (Nat.zero_le N) b hb).rows (initialMatrix b) (p+1) (Test.rowFactor (p+1)) :=
  rows s p _ b hb

theorem initial_bounded :
    (test s p (Nat.zero_le N) b hb).bounded (initialCon b) p 1 (width ι H 0 p) := by
  intro k j hj z a
  have h := initial_item s p b hb a
  have hc := hb.bounded (atLevel s p 0 k) p 0 j hj _ h
  rw [zero_add] at hc
  exact hc.change (push (inject b)).send
    (fun _ => send_at s p (Nat.zero_le N) b hb (k:=k) (r:=height ι H 0 p)
      (paid s p k (Nat.zero_le N)).initial)

end Plan
end HaefligerThurston.Fourier.Center
