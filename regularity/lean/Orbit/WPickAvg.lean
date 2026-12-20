import Orbit.WSeq
import Orbit.PFormLaws

/-! The empirical observations follow their full finite averages for every fixed
choice of actor sequences and every fixed template size and bound. -/

noncomputable section
namespace HTOrbit.WSeq
open Filter
open scoped Topology

variable {d : Shape} {x : E d} {r δ β a L : ℝ}

lemma pick_ctrl (S : WSeq x r δ β a L) {g : Maps d} (hg : uniformD g) :
    ∀ᶠ m in atTop, ctrl (S.C m) (g m) := by
  obtain ⟨A,_,hA⟩ := hg
  filter_upwards [S.hC.eventually (eventually_ge_atTop A)] with m hm
  exact ⟨(hA m).1.mono hm hm, (hA m).2.mono hm hm⟩

lemma pick_form (S : WSeq x r δ β a L) {C : ℝ} {J : ℕ} {W : ℕ → Weight d}
    (hW : ∀ m, Form (S.G m) C J (W m)) :
    ∀ᶠ m in atTop, Form (S.G m) (S.C m) (S.J m) (W m) := by
  filter_upwards [S.hC.eventually (eventually_ge_atTop C),
    S.hJ.eventually (eventually_ge_atTop J)] with m hc hj
  exact (hW m).mono hc hj

lemma gram_avg_close (S : WSeq x r δ β a L) (g h : Maps d) (hg : uniformD g)
    (hh : uniformD h) {C C' : ℝ} {J J' : ℕ} (W V : ℕ → Weight d)
    (hW : ∀ m, Form (S.G m) C J (W m)) (hV : ∀ m, Form (S.G m) C' J' (V m))
    (i j : Fin d.p) :
    Tendsto (fun m => (S.G m).gram (S.z m) i j (g m) (h m) (W m) (V m) -
      avg (fun y : Cell d (S.N m) → Fin (S.N m) × S.Ω m =>
        (S.G m).gram (sample (Function.uncurry (S.u m)) y) i j (g m) (h m) (W m) (V m)))
      atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ S.hη
  filter_upwards [S.pick_ctrl hg, S.pick_ctrl hh, S.pick_form hW, S.pick_form hV]
    with m cg ch cw cv
  rw [Real.norm_eq_abs]
  have hc : 0 ≤ S.C m := zero_le_one.trans (S.one m)
  exact S.pick m ⟨g m, h m, W m, V m, fun _ => 0, cg, ch, cw, cv,
    fun _ => by rwa [abs_zero],
    fun _ _ => by rw [sub_self, abs_zero]; exact mul_nonneg hc dist_nonneg⟩ (.gram i j)

lemma pick_lip (S : WSeq x r δ β a L) {w : Weight d} (hw : lip w) :
    ∀ᶠ m in atTop, (∀ x, |w m x| ≤ S.C m) ∧
      ∀ x y, |w m x - w m y| ≤ S.C m * dist x y := by
  obtain ⟨B, _, hb, hl⟩ := hw
  filter_upwards [S.hC.eventually (eventually_ge_atTop B)] with m hm
  exact ⟨fun x => (hb m x).trans hm,
    fun x y => (hl m x y).trans (mul_le_mul_of_nonneg_right hm dist_nonneg)⟩

lemma weak_avg_close (S : WSeq x r δ β a L) (g : Maps d) (hg : uniformD g)
    {C : ℝ} {J : ℕ} (W : ℕ → Weight d) (hW : ∀ m, Form (S.G m) C J (W m))
    (i : Fin d.p) (w : Weight d) (hw : lip w) :
    Tendsto (fun m => (S.G m).weak (S.z m) i (g m) (W m) (w m) -
      avg (fun y : Cell d (S.N m) → Fin (S.N m) × S.Ω m =>
        (S.G m).weak (sample (Function.uncurry (S.u m)) y) i (g m) (W m) (w m)))
      atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ S.hη
  filter_upwards [S.pick_ctrl hg, S.pick_form hW, S.pick_lip hw] with m cg cw hl
  rw [Real.norm_eq_abs]
  exact S.pick m ⟨g m, g m, W m, W m, w m, cg, cg, cw, cw, hl.1, hl.2⟩ (.weak i)

end HTOrbit.WSeq
