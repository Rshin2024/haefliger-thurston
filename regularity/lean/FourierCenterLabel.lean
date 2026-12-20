import FourierCenterCoords
/-!
# Addition of controlled labels in one central layer

The cost of multiplying two vertices in a real Fourier group is the
sum of the two allowances. Outliers use the same final precision N
before and after the addition.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Center
open Smooth Prefix Prefix.Graded Prefix.Torus Wall.Tuples Finset
variable {ι : Type} [Fintype ι] {N a m : ℕ} {t H h R B : ℝ}
  {U V W Z : Torus.Field ι} {S : Set (Space ι)}

def InSpace (S : Set (Space ι)) (F : Torus.Field ι) :=
  ∀ v ∈ S, Torus.Invariant v F

lemma InSpace.zero (S : Set (Space ι)) : InSpace S 0 := fun _ _ _ => rfl

lemma InSpace.add (u : InSpace S U) (v : InSpace S V) : InSpace S (U+V) :=
  fun x hx y => congrArg₂ (· + ·) (u x hx y) (v x hx y)

lemma InSpace.sub (u : InSpace S U) (v : InSpace S V) : InSpace S (U-V) :=
  fun x hx y => congrArg₂ (· - ·) (u x hx y) (v x hx y)

lemma InSpace.smul (u : InSpace S U) (t : ℝ) : InSpace S (t • U) :=
  fun x hx y => congrArg (fun z => t • z) (u x hx y)

lemma cut_add (hu : Continuous U) (hv : Continuous V) {i : ι}
    (u : Witness.Cut t H h R N a (modes U i)) (v : Witness.Cut t H h B N a (modes V i)) :
    Witness.Cut t H h (R+B) N a (modes (U+V) i) := by
  refine ⟨fun k => ?_,fun k hk => ?_,fun k hk => ?_⟩ <;> rw [modes_add hu hv]
  · exact (norm_add_le _ _).trans (add_le_add (u.1 k) (v.1 k))
  · rw [mul_add]
    exact (norm_add_le _ _).trans (add_le_add (u.2.1 k hk) (v.2.1 k hk))
  · rw [u.2.2 k hk,v.2.2 k hk,add_zero]

structure Label (N a : ℕ) (t H h R : ℝ) (S : Set (Space ι)) (U V : Torus.Field ι) : Prop where
  left : InSpace S U
  right : InSpace S V
  size : Stage.Last.Label N t H h R a U V

namespace Label

lemma zero (N a : ℕ) (H h : ℝ) (S : Set (Space ι)) (ht : 0≤t) (hr : 0≤R) :
    Label N a t H h R S 0 0 := by
  have e (i : ι) : Witness.Cut t H h R N a (modes 0 i) := by
    refine ⟨fun k => ?_,fun k _ => ?_,fun k _ => modes_zero _ _⟩ <;> rw [modes_zero,norm_zero]
    · exact hr
    · positivity
  exact ⟨InSpace.zero _,InSpace.zero _,e,e,fun i k => by rw [sub_self,norm_zero];positivity⟩

lemma mono (ht : 0≤t) (e : R≤B) (u : Label N a t H h R S U V) :
    Label N a t H h B S U V :=
  ⟨u.left,u.right,fun i => Witness.Cut.enlarge ht e (u.size.1 i),
    fun i => Witness.Cut.enlarge ht e (u.size.2.1 i),
    fun i k => (u.size.2.2 i k).trans (mul_le_mul_of_nonneg_left e ht)⟩

lemma add (u : Label N a t H h R S U V) (v : Label N a t H h B S W Z)
    (h₁ : Continuous U) (h₂ : Continuous V) (h₃ : Continuous W) (h₄ : Continuous Z) :
    Label N a t H h (R+B) S (U+W) (V+Z) := by
  refine ⟨u.left.add v.left,u.right.add v.right,
    fun i => cut_add h₁ h₃ (u.size.1 i) (v.size.1 i),
    fun i => cut_add h₂ h₄ (u.size.2.1 i) (v.size.2.1 i),fun i k => ?_⟩
  rw [modes_add h₁ h₃,modes_add h₂ h₄,add_sub_add_comm,mul_add]
  exact (norm_add_le _ _).trans (add_le_add (u.size.2.2 i k) (v.size.2.2 i k))

lemma diagonal (ht : 0 ≤ t) (hr : 0 ≤ R) (u : InSpace S U)
    (hu : ∀ i, Witness.Cut t H h R N a (modes U i)) : Label N a t H h R S U U :=
  ⟨u,u,hu,hu,fun _ _ => by rw [sub_self,norm_zero];exact mul_nonneg ht hr⟩

end Label

end HaefligerThurston.Fourier.Center
