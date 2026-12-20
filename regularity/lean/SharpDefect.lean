import WeightedCECurrent

/-!
# The endpoint of the degree-two weight transfer

A bilinear pairing with alternating derived trilinear form is symmetric
on the derived subspace. We prove this explicitly, then use it at weights
a, b, b with a≥b. The argument is rational throughout.
-/
namespace HaefligerThurston.Sharp
open HaefligerThurston.WeightedCE
variable {ι A M : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℚ A]
  [AddCommGroup M] [Module ℚ M] {C : Chart ι A} {S T : Submodule ℚ (ι → A)}
  {D : Pairing ι A M}
local notation "⟪" X ", " Y "⟫" => vfBracket C X Y

def Twisted (C : Chart ι A) (S : Submodule ℚ (ι → A)) (D : Pairing ι A M) : Prop :=
  ∀ P, ∀ X ∈ S, ∀ Y ∈ S, D (vfBracket C P X) Y = -D (vfBracket C P Y) X

def derived (C : Chart ι A) (S : Submodule ℚ (ι → A)) :=
  Submodule.span ℚ {v | ∃ X ∈ S, ∃ Y ∈ S, vfBracket C X Y = v}

lemma anti (C : Chart ι A) (X Y : ι → A) : vfBracket C X Y = -vfBracket C Y X := by
  funext i
  simp only [vfBracket, Pi.neg_apply,neg_sub]

namespace Twisted

variable (h : Twisted C S D) (s : Supported C S)
include h

lemma cyclic {X Y Z : ι → A} (hx : X ∈ S) (hz : Z ∈ S) :
    D ⟪X,Y⟫ Z = D ⟪Y,Z⟫ X := by
  rw [anti C X Y,map_neg,LinearMap.neg_apply,h Y _ hx _ hz,neg_neg]

include s

lemma four {a b c d : ι → A} (ha : a ∈ S) (_hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) :
    D ⟪a,b⟫ ⟪c,d⟫ = D ⟪d,a⟫ ⟪b,c⟫ + D ⟪a,c⟫ ⟪b,d⟫ := by
  have e := vf_jacobi C b c d
  have eq := (eq_sub_iff_add_eq.mp e).symm
  rw [h.cyclic ha (s.mixed _ _ hd),eq,map_add,LinearMap.add_apply,
    h.cyclic (s.mixed _ _ hc) ha,h.cyclic hc ha,h.cyclic (s.mixed _ _ hd) hc]

lemma rotate {a b c d : ι → A} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) :
    D ⟪a,b⟫ ⟪c,d⟫ - D ⟪c,d⟫ ⟪a,b⟫ = D ⟪d,a⟫ ⟪b,c⟫ - D ⟪b,c⟫ ⟪d,a⟫ := by
  rw [h.four s ha hb hc hd,h.four s hc hd ha hb,anti C c a,anti C d b,
     map_neg,map_neg,LinearMap.neg_apply,neg_neg,add_sub_add_right_eq_sub]

lemma four_symmetric {a b c d : ι → A} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) :
    D ⟪a,b⟫ ⟪c,d⟫ = D ⟪c,d⟫ ⟪a,b⟫ := by
  have e := (h.rotate s ha hb hc hd).trans (h.rotate s hd ha hb hc)
  let x := D ⟪a,b⟫ ⟪c,d⟫ - D ⟪c,d⟫ ⟪a,b⟫
  have eq : x + x = 0 := by
    have he : x = -x := e.trans (neg_sub _ _).symm
    exact (congrArg (fun y => x + y) he).trans (add_neg_cancel x)
  have hh : (2:ℚ) • x = 0 := by rw [two_smul,eq]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left (by norm_num))

theorem symmetric {X Y : ι → A} (hx : X ∈ derived C S) (hy : Y ∈ derived C S) :
    D X Y = D Y X := by
  induction hx using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨c,hc,d,hd,rfl⟩ := hy
      exact h.four_symmetric s ha hb hc hd
    | zero => simp
    | add _ _ _ _ i j => simp [i,j]
    | smul r _ _ i => simp [i]
  | zero => simp
  | add _ _ _ _ i j => simp [i,j]
  | smul r _ _ i => simp [i]

end Twisted
end HaefligerThurston.Sharp
