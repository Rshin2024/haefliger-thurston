import Reindex

/-! Transport of estimates and of complete simultaneous observations. -/
noncomputable section
namespace HaefligerThurston.Receipt
open Rapid Filter Real Set Metric ThinArray ThinArray.Slit
open scoped Classical ContDiff RealInnerProductSpace
open AffinePlot (Point last)
open Placement.Linear (Relabel)
variable {I J K E F : Type} {a : Weight I} {b : Weight J}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ}

namespace Reindex
variable (f : Reindex a b) {w : Witness a}

lemma rate {c : I → ℝ} (h : Assembly.Rates.Rapid w.val c) :
    Assembly.Rates.Rapid (f.lift w).val (f.use c 0) := by
  intro M hm
  obtain ⟨C,hc,he⟩ := h M hm
  refine ⟨C,hc,?_⟩
  intro j
  cases e : f.idx j with
  | none => rw [f.miss e];exact mul_nonneg hc (exp_pos _).le
  | some _ => rw [f.hit e,f.same w e];exact he _

lemma field {x : I → E → F} (h : Field w x) : Field (f.lift w) (f.use x 0) := by
  constructor
  · intro j
    cases e : f.idx j with
    | none => rw [f.miss e];exact contDiff_const
    | some _ => rw [f.hit e];exact h.smooth _
  intro k
  obtain ⟨c,hc,he⟩ := h.norm k
  refine ⟨_,f.rate hc,?_⟩
  intro j
  cases e : f.idx j with
  | none =>
    rw [f.miss e,f.miss e]
    exact fun _ => Rapid.vanished (Eventually.of_forall (fun _ => rfl)) k
  | some _ => rw [f.hit e,f.hit e];exact he _

structure Sends (x : I → Point n → E → E) (y : J → Point n → E → E) : Prop where
  hit : ∀ {i j}, f.idx j = some i → y j = x i
  miss : ∀ {j}, f.idx j = none → ∀ t z, y j t z = z

variable {f} {x : I → Point n → E → E} {y : J → Point n → E → E}

lemma Sends.rapid (k : f.Sends x y) (h : Extension w (fun i t z => x i t z - z)) :
    Extension (f.lift w) (fun j t z => y j t z - z) := by
  obtain ⟨v,hv,he⟩ := h
  refine ⟨_,f.field hv,?_⟩
  filter_upwards [f.transfer he] with j hj
  intro t z
  cases e : f.idx j with
  | none => rw [f.miss e,k.miss e,sub_self];rfl
  | some _ => rw [f.hit e,k.hit e];exact hj _ e t z

end Reindex
end HaefligerThurston.Receipt
