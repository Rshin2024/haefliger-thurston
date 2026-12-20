import EvaluationAllMatches
/-!
# Multiplication, inversion and conjugation of controlled transformations

The action of a transformation on the uniform quotient is unique. Maps
having identity action in precision N give a conjugation-stable subgroup
inside the transformations carrying actions in both directions.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Smooth Hopf
variable {ι J : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {s : ℝ}
    {G H : Transform ι J} {Z W : End (time ι J) n}

lemma end_ext {A : Type} [CommRing A] [Algebra ℚ A] {z : A} {n : ℕ}
    (V W : End z n) (h : ∀ f, V (proj z n f) = W (proj z n f)) : V = W := by
  apply LinearMap.ext;intro x
  obtain ⟨f,rfl⟩ := (divisible z n).mkQ_surjective x
  exact h f

lemma Carries.unique (h : Carries n G Z) (k : Carries n G W) : Z = W := by
  apply end_ext (z:=time ι J) (n:=n)
  intro f
  obtain ⟨g,hg,he⟩ := h f
  obtain ⟨v,hv,hq⟩ := k f
  have e : g=v := by
    apply Subtype.ext;funext p;apply Subtype.ext;funext y
    exact (hg p y).trans (hv p y).symm
  subst v
  exact he.symm.trans hq

lemma Carries.cancel (h : Carries n G Z) (k : Carries n G⁻¹ W) : Z*W = 1 := by
  have q := k.mul h
  rw [inv_mul_cancel] at q
  exact q.unique (Carries.one ι J n)

def Admissible (s : ℝ) (n : ℕ) (G : Transform ι J) :=
  Regular s G ∧ Carries 1 G 1 ∧ ∃ Z, Carries n G Z

lemma Admissible.mul (h : Admissible s n G) (k : Admissible s n H) : Admissible s n (G*H) := by
  obtain ⟨Z,hZ⟩ := h.2.2
  obtain ⟨W,hW⟩ := k.2.2
  exact ⟨h.1.mul k.1,by simpa only [mul_one] using h.2.1.mul k.2.1,W*Z,hZ.mul hW⟩

def group (ι J : Type) [Fintype ι] [DecidableEq ι] (s : ℝ) (n : ℕ) :
    Subgroup (Transform ι J) where
  carrier := {G | Admissible s n G ∧ Admissible s n G⁻¹}
  one_mem' := by
    have h : Admissible s n (1 : Transform ι J) :=
      ⟨Regular.one _ _ _,Carries.one _ _ _,1,Carries.one _ _ _⟩
    exact ⟨h,by rw [inv_one];exact h⟩
  mul_mem' := by
    intro a b ha hb
    exact ⟨Admissible.mul ha.1 hb.1,by rw [mul_inv_rev];exact Admissible.mul hb.2 ha.2⟩
  inv_mem' := by
    intro a ha
    exact ⟨ha.2,by rw [inv_inv];exact ha.1⟩

abbrev GroupAt (ι J : Type) [Fintype ι] [DecidableEq ι] (s : ℝ) (n : ℕ) :=
  ↥(group ι J s n)

def Silent (g : GroupAt ι J s n) := Carries n g.val 1

namespace GroupAt
variable (g : GroupAt ι J s n)

lemma forward : Admissible s n g.val := g.property.1
lemma backward : Admissible s n g.val⁻¹ := g.property.2
lemma regular : Regular s g.val := g.forward.1
lemma high (hs : s ≤ 1) : Error 1 (actual g.val) (fixed ι J) :=
  ⟨g.forward.2.1.rel,g.regular.support hs,fixed_support _ _⟩

end GroupAt

namespace Silent
variable {g h : GroupAt ι J s n}

lemma low (hs : s ≤ 1) (hg : Silent g) : Error n (actual g.val) (fixed ι J) :=
  ⟨(show Carries n g.val 1 from hg).rel,g.regular.support hs,fixed_support _ _⟩

lemma of_common (hg : Carries n g.val Z) (hh : Carries n h.val Z) : Silent (g⁻¹*h) := by
  obtain ⟨W,hw⟩ := g.backward.2.2
  have he := hw.mul hh
  rw [hg.cancel hw] at he
  exact he

lemma conj (hh : Silent h) (g : GroupAt ι J s n) : Silent (g*h*g⁻¹) := by
  obtain ⟨V,hv⟩ := g.forward.2.2
  obtain ⟨W,hw⟩ := g.backward.2.2
  have he := (hv.mul (show Carries n h.val 1 from hh)).mul hw
  have hj := (hv.mul hw)
  rw [mul_inv_cancel] at hj
  rw [one_mul,hj.unique (Carries.one ι J n)] at he
  exact he

end Silent
end HaefligerThurston.Evaluation
