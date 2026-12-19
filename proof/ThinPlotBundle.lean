import ThinPlotExtension

/-!
# Turning a rapid family into a diffeomorphism of the product

A compactly supported smooth permutation fixing its first coordinate
has compactly supported smooth fibers with joint smooth inverses.
The same uniform compact support radius works for every fiber.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Rapid Filter AffinePlot Set Metric
open scoped ContDiff

variable {T E : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def Vertical (g : Diff (T × E)) := ∀ z : T × E, (g • z).1 = z.1

variable {g : Diff (T × E)}

lemma Vertical.inv (h : Vertical g) : Vertical g⁻¹ := by
  intro z
  exact (h (g⁻¹ • z)).symm.trans (congrArg Prod.fst (smul_inv_smul _ _))

def Vertical.fiber (h : Vertical g) (t : T) : Equiv.Perm E where
  toFun x := (g • (t,x)).2
  invFun x := (g⁻¹ • (t,x)).2
  left_inv x := by
    have e : (t,(g • (t,x)).2) = g • (t,x) := Prod.ext (h (t,x)).symm rfl
    dsimp only
    rw [e,inv_smul_smul]
  right_inv x := by
    have e : (t,(g⁻¹ • (t,x)).2) = g⁻¹ • (t,x) := Prod.ext (h.inv (t,x)).symm rfl
    dsimp only
    rw [e,smul_inv_smul]

def Vertical.slice (h : Vertical g) (t : T) : Diff E := by
  refine ⟨h.fiber t,((Rapid.smooth g).comp (contDiff_const.prodMk contDiff_id)).snd,
    ((Rapid.smooth g⁻¹).comp (contDiff_const.prodMk contDiff_id)).snd,?_⟩
  obtain ⟨R,hr⟩ := Rapid.support g
  exact ⟨R,fun x hx => congrArg Prod.snd (hr (t,x) (hx.trans_le (norm_snd_le (t,x))))⟩

lemma Vertical.covers (h : Vertical g) : Covers g h.slice :=
  fun t x => Prod.ext (h (t,x)) rfl

lemma Covers.bound {p : T → Diff E} (h : Covers g p) {R : ℝ} (he : Inside g.val R) (t : T) :
    Inside (p t).val R := by
  intro x hx
  have e : g • (t,x) = (t,x) := he _ (hx.trans_le (norm_snd_le (t,x)))
  rw [h] at e
  exact congrArg Prod.snd e

lemma Covers.admits {n : ℕ} {g : Diff (Param n × E)} {p : Param n → Diff E} (h : Covers g p) :
    Admits (fun t : Point n => p t.val) := by
  obtain ⟨R,hr⟩ := Rapid.support g
  exact ⟨p,⟨R,univ,isOpen_univ,subset_univ _,fun t _ => h.bound hr t,
    fun _ _ => h.smooth.contDiffAt⟩,fun _ => rfl⟩

variable {I : Type} {a : Weight I} {w : Witness a}

lemma Joint.field {p : I → T → Diff E} (h : Joint w.val p) :
    Field w (fun i (z : T × E) => move (p i z.1) z.2) := by
  obtain ⟨G,hG,h⟩ := h
  have hf : Field w (fun i => move (G i)) := ⟨fun i => smooth_move _,hG.1⟩
  have e : (fun i (z : T × E) => move (p i z.1) z.2) =
      (fun i => ContinuousLinearMap.snd ℝ T E ∘ move (G i)) := by
    funext i z
    change _ = (G i • (z.1,z.2) - z).2
    rw [h i]
    rfl
  rw [e]
  exact hf.post _

lemma Joint.varying {n : ℕ} {p : I → Param n → Diff E} (h : Joint w.val p) :
    Varying w (fun i (t : Point n) => p i t.val) :=
  ⟨_,h.field,Eventually.of_forall (fun _ _ _ => rfl)⟩

end HaefligerThurston.ThinArray
