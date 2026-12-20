import Range.AMoveCoeffs
import Range.AExtend
import Range.AGridDef
import Range.AJoinDef

/-! Finite-order forward and reverse extensions of one legal unit translation.
The decreasing step fixes an address when its selected coordinate is zero. -/

noncomputable section
namespace HTRange.A.Digits
open FiniteTransport Metric

variable {p n d B L J : ℕ} {s : Params p n d B L J}

private lemma move_chart_mem (g : Grid p n d B) (a : Addr p) (x : E n) (hx : ‖x‖ ≤ 1) :
    g.chart a x ∈ g.slot a := by
  have hr : 0 ≤ g.rad a := (pow_pos g.pos _).le
  rw [Grid.slot, mem_closedBall, Grid.chart, dist_eq_norm, add_sub_cancel_left,
    norm_smul, Real.norm_of_nonneg hr]
  exact mul_le_of_le_one_right hr hx

private theorem extend_step (V : Digits s)
    (lay : ∀ j, Nonempty (Layer V.grid s.H j)) (e : Addr p → Addr p)
    (hg : ∀ a b, Legal B a → Legal B b → ∀ j, Near B (j+1) a b →
      (Legal B (e a) ↔ Legal B (e b)) ∧ Near B j (e a) (e b))
    (he : ∀ a, (e a).1 = a.1)
    (hs : ∀ j a, Legal B a → Legal B (e a) → j ≤ a.1 →
      dist (V.F j (e a)) (V.F j a) ≤ V.D / (B:ℝ)^j) :
    ∃ F : E n → E n, ContDiff ℝ (d+1) F ∧
      ∀ a, Legal B a → Legal B (e a) → ∀ x : E n, ‖x‖ ≤ 1 →
        F (V.grid.chart a x) = V.grid.chart (e a) x := by
  obtain ⟨U,hU,hval⟩ := extend_series lay (V.moveCoeff e) (V.moveCoeff_near e hg he)
    ⟨2*V.D, V.moveCoeff_bound e hs⟩
  refine ⟨fun z => z + U z, contDiff_id.add hU, ?_⟩
  intro a ha hb x hx
  change V.grid.chart a x + U (V.grid.chart a x) = V.grid.chart (e a) x
  rw [hval a ha _ (move_chart_mem _ _ _ hx), V.moveCoeff_sum e hb (he a)]
  change V.center a + s.q^(a.1+1) • x + (V.center (e a) - V.center a) =
    V.center (e a) + s.q^((e a).1+1) • x
  rw [he]
  abel

private lemma dec_step (V : Digits s) (i : Fin p) (j : ℕ) (a : Addr p)
    (ha : Legal B a) (hd : Legal B (dec a i)) (hj : j ≤ a.1) :
    dist (V.F j (dec a i)) (V.F j a) ≤ V.D / (B:ℝ)^j := by
  by_cases hi : 0 < a.2 i
  · have hi' := inc_dec a i hi
    have h := V.step j (dec a i) i hd (by rw [hi']; exact ha) hj
    rw [hi', dist_comm] at h
    exact h
  · have he : dec a i = a := by
      have hz := Nat.eq_zero_of_not_pos hi
      refine Prod.ext rfl ?_
      funext j
      by_cases hji : j = i
      · subst j
        simp [dec, hz]
      simp [dec, hji]
    rw [he, dist_self]
    exact div_nonneg V.Dpos (pow_nonneg (Nat.cast_nonneg _) j)

/-- The unit address translation has two globally defined extensions at the
required finite order, with inverse coordinate formulas on all legal slots. -/
theorem maps_inc (V : Digits s) (lay : ∀ j, Nonempty (Layer V.grid s.H j)) (i : Fin p) :
    Maps V.grid (fun a => inc a i) := by
  obtain ⟨F,hF,hf⟩ := V.extend_step lay (fun a => inc a i)
    (fun _ _ ha hb _ h => ⟨inc_legal_iff s.hB ha hb h i, near_inc s.hB ha hb h i⟩)
    (fun _ => rfl) (fun j a => V.step j a i)
  obtain ⟨G,hG,hg⟩ := V.extend_step lay (fun a => dec a i)
    (fun _ _ ha hb _ h => ⟨iff_of_true (legal_dec ha i) (legal_dec hb i),
      near_dec s.hB ha hb h i⟩) (fun _ => rfl) (V.dec_step i)
  refine ⟨F,G,hF,hG,?_⟩
  intro a ha hb x hx
  have hr := hg (inc a i) hb (legal_dec hb i) x hx
  rw [dec_inc] at hr
  exact ⟨hf a ha hb x hx, hr⟩

end HTRange.A.Digits
