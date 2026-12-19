import PlusGermCut
import LiftFrameCone

/-!
# Correction commutes with the derivative

On the image of an oriented string all relative edge signs are positive.
Consequently one positive frame at a live cut suffices to recover the
original oriented string exactly.
-/
noncomputable section
namespace HaefligerThurston.Geometric.Plus
open scoped Topology
open ReadCut Filter

variable {n : ℕ} {r s : ℝ} {z : BGL n} {a : BGamma n}

abbrev LiveAt (r : ℝ) (z : BGL n) := Live (bar (G n)) r z

lemma live_normal (r : ℝ) (a : BGamma n) :
    LiveAt r (normalBundle n a) ↔ Live (gamma (Model n)) r a := by
  induction a using Quot.ind with | mk _ => exact Iff.rfl

lemma linear_id (z : BGL n) : (linearSystem n).linear.realize z = z := by
  induction z using Quot.ind with | mk _ => rfl

lemma coherent_linear (F : Frame z) : (linearSystem n).Coherent z F.M := by
  intro r s hr hs
  rw [linear_id]
  exact F.agrees hr hs

lemma coherent_germ (F : Frame (normalBundle n a)) :
    (germSystem n).Coherent a F.M :=
  fun r s hr hs => F.agrees ((live_normal r _).mpr hr) ((live_normal s _).mpr hs)

lemma positive_edge (w : BGLPlus n) (hr : LiveAt r (forgetLinear n w))
    (hs : LiveAt s (forgetLinear n w)) :
    Positive (edge (G n) r s (forgetLinear n w)) := by
  induction w using Quot.ind with
  | mk x =>
    obtain ⟨k,t,A⟩ := x
    obtain ⟨i,hi⟩ := hr
    obtain ⟨j,hj⟩ := hs
    exact (congrArg Positive (edge_cell A.val hi hj)).mpr (A.property i j)

def AllPositive (F : Frame z) : Prop := ∀ r, LiveAt r z → Positive (F.M r)

lemma propagate (F : Frame z) (w : BGLPlus n) (e : z = forgetLinear n w)
    (h : LiveAt r z) (p : Positive (F.M r)) : AllPositive F := by
  subst z
  intro s hs
  rw [← F.agrees h hs]
  exact (positive_edge w h hs).mul p

def orientLinear (z : BGL n) (F : Frame z) : BGLPlus n :=
  (linearSystem n).correct (pole n) z F.M

def orientGerm (a : BGamma n) (F : Frame (normalBundle n a)) : BGammaPlus n :=
  (germSystem n).correct (positiveOrigin n) a F.M

lemma orientLinear_fixed (F : Frame z) (w : BGLPlus n) (e : z = forgetLinear n w)
    (h : AllPositive F) : orientLinear z F = w := by
  subst z
  exact (linearSystem n).correct_fixed _ w (coherent_linear F) h

lemma orientGerm_fixed (F : Frame (normalBundle n a)) (w : BGammaPlus n)
    (e : a = forgetGerm n w) (h : AllPositive F) : orientGerm a F = w := by
  subst a
  exact (germSystem n).correct_fixed _ w (coherent_germ F)
    (fun r hr => h r ((live_normal r _).mpr hr))

lemma normal_correct (a : BGamma n) (F : Frame (normalBundle n a)) :
    classifier n (orientGerm a F) = orientLinear (normalBundle n a) F := by
  induction a using Quot.ind with
  | mk x =>
    obtain ⟨k,t,A⟩ := x
    obtain ⟨r,i,hi⟩ := exists_live (gamma (Model n)) ((gamma _).cell t A)
    have h₁ := (germSystem n).correct_cell (positiveOrigin n) A (coherent_germ F) hi
    have h₂ := (linearSystem n).correct_cell (pole n) (normalSimplex _ _ A)
      (coherent_linear F) hi
    refine (congrArg (classifier n) h₁).trans (Eq.trans ?_ h₂.symm)
    apply congrArg ((barPlus n).cell t)
    exact Subtype.ext (Subtype.ext (funext fun j => funext fun l =>
      (germSystem n).act_linear k _ A j l))

end HaefligerThurston.Geometric.Plus
