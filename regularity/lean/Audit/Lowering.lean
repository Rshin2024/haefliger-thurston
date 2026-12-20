import Audit.Inclusion
import Audit.Comparison

/-! The usual change of regularity on consecutive-arrow strings commutes
with the comparison of the two path fibers. -/

noncomputable section
namespace RegularityProfile.Audit
open scoped Topology unitInterval

variable {R S : Regularity} (h : R.val ≤ S.val) {n k : ℕ}

/-- Apply the same lower-regularity inclusion to each consecutive edge. -/
def lowerString (n k : ℕ) : C(@GermString S n k, @GermString R n k) where
  toFun g := ⟨(g.val.1,fun i => Forget.arrow h (g.val.2 i)), fun i =>
    ⟨(Forget.arrow_source h _).trans (g.property i).1,
      (Forget.arrow_target h _).trans (g.property i).2⟩⟩
  continuous_toFun := (continuous_subtype_val.fst.prodMk (continuous_pi fun i =>
    (Forget.arrow_continuous h n).comp ((continuous_apply i).comp
      continuous_subtype_val.snd))).subtype_mk _

theorem lower_adjacent (p : @GermNerve S n k) :
    lowerString h n k (@germStringHomeo S n k p) =
      @germStringHomeo R n k (Forget.nerve h p) := rfl

theorem lower_face (n k : ℕ) (i : V (k+1)) (y : @GermString S n (k+1)) :
    lowerString h n k (@stringFace S n k i y) =
      @stringFace R n k i (lowerString h n (k+1) y) := by
  obtain ⟨p,rfl⟩ := (@germStringHomeo S n (k+1)).surjective y
  rw [← @germStringHomeo_face S n k, lower_adjacent, lower_adjacent,
    Forget.nerve_face, @germStringHomeo_face R n k]

def lowerRealization (n : ℕ) : C(@BGermString S n, @BGermString R n) :=
  fatMap (@stringFace S n) (@stringFace R n) (lowerString h n) (lower_face h n)

theorem lower_square (z : @BGamma S n) :
    lowerRealization h n (@germRealizationHomeo S n z) =
      @germRealizationHomeo R n (Forget.realization h n z) := by
  induction z using Quot.ind with | mk _ => rfl

theorem lower_normal (z : @BGermString S n) :
    @stringNormal R n (lowerRealization h n z) = @stringNormal S n z := by
  obtain ⟨p,rfl⟩ := (@germRealizationHomeo S n).surjective z
  rw [lower_square, ← @normal_square R n, ← @normal_square S n, Forget.normal_square]

def lowerFiber (n : ℕ) : C(@StringFiber S n, @StringFiber R n) where
  toFun z := ⟨(lowerRealization h n z.val.1,z.val.2),
    z.property.1.trans (lower_normal h _).symm, z.property.2⟩
  continuous_toFun :=
    (((lowerRealization h n).continuous.comp continuous_subtype_val.fst).prodMk
      continuous_subtype_val.snd).subtype_mk _

theorem forget_strings {r s : ℕ∞} {hr : 1 ≤ r} {hs : 1 ≤ s} (hle : r ≤ s)
    (z : Fiber s hs n) :
    @stringFiberHomeo ⟨r,hr⟩ n (forget (hr:=hr) hle n z) =
      lowerFiber (R:=⟨r,hr⟩) (S:=⟨s,hs⟩) hle n (@stringFiberHomeo ⟨s,hs⟩ n z) :=
  Subtype.ext (Prod.ext (lower_square (R:=⟨r,hr⟩) (S:=⟨s,hs⟩) hle z.val.1).symm rfl)

end RegularityProfile.Audit
