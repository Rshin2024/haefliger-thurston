import Peak.WSeq
import Peak.WPickForm

/-! The empirical observations follow their full finite averages for every fixed
choice of actor sequences and every fixed template size and bound. -/

noncomputable section
namespace Peak.WSeq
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
    (hh : uniformD h) {C : ℝ} {J : ℕ} (W V : ℕ → Weight d)
    (hW : ∀ m, Form (S.G m) C J (W m)) (hV : ∀ m, Form (S.G m) C J (V m))
    (i j : Fin d.p) :
    Tendsto (fun m => (S.G m).gram (S.z m) i j (g m) (h m) (W m) (V m) -
      avg (fun y : Cell d (S.N m) → Fin (S.N m) × S.Ω m =>
        (S.G m).gram (sample (Function.uncurry (S.u m)) y) i j (g m) (h m) (W m) (V m)))
      atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ S.hη
  filter_upwards [S.pick_ctrl hg, S.pick_ctrl hh, S.pick_form hW, S.pick_form hV]
    with m cg ch cw cv
  rw [Real.norm_eq_abs]
  exact S.pick m ⟨g m, h m, W m, V m, cg, ch, cw, cv⟩ (.gram i j)

lemma first_avg_close (S : WSeq x r δ β a L) (g : Maps d) (hg : uniformD g)
    {C : ℝ} {J : ℕ} (W : ℕ → Weight d) (hW : ∀ m, Form (S.G m) C J (W m)) :
    Tendsto (fun m => (S.G m).first (S.z m) (g m) (W m) -
      avg (fun y : Cell d (S.N m) → Fin (S.N m) × S.Ω m =>
        (S.G m).first (sample (Function.uncurry (S.u m)) y) (g m) (W m)))
      atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ S.hη
  filter_upwards [S.pick_ctrl hg, S.pick_form hW] with m cg cw
  rw [Real.norm_eq_abs]
  exact S.pick m ⟨g m, g m, W m, W m, cg, cg, cw, cw⟩ .first

lemma second_avg_close (S : WSeq x r δ β a L) (g : Maps d) (hg : uniformD g)
    {C : ℝ} {J : ℕ} (W : ℕ → Weight d) (hW : ∀ m, Form (S.G m) C J (W m))
    (i : Fin d.p) :
    Tendsto (fun m => (S.G m).second (S.z m) i (g m) (W m) -
      avg (fun y : Cell d (S.N m) → Fin (S.N m) × S.Ω m =>
        (S.G m).second (sample (Function.uncurry (S.u m)) y) i (g m) (W m)))
      atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ S.hη
  filter_upwards [S.pick_ctrl hg, S.pick_form hW] with m cg cw
  rw [Real.norm_eq_abs]
  exact S.pick m ⟨g m, g m, W m, W m, cg, cg, cw, cw⟩ (.second i)

end Peak.WSeq
