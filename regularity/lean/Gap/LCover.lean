import Gap.LData

/-!
# A finite continuous partition for measurements on the fixed interval

We take inverse images of open norm balls in H, choose a finite subcover,
and normalize continuous weights by a sum which is positive on K.
-/
noncomputable section
namespace Gap.Local

theorem cover (v : ℝ → H) (hv : Continuous v) {δ : ℝ} (hδ : 0 < δ) :
    Nonempty (Cover v δ) := by
  let V := fun u : K => {t : ℝ | ‖v t - v u.val‖ < δ}
  have ho (u : K) : IsOpen (V u) :=
    isOpen_lt (hv.sub continuous_const).norm continuous_const
  have hcover : K ⊆ ⋃ u : K, V u := by
    intro t ht
    refine Set.mem_iUnion.mpr ⟨⟨t,ht⟩,?_⟩
    change ‖v t - v t‖ < δ
    rwa [sub_self,norm_zero]
  have hc : IsCompact K := isCompact_Icc
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover V ho hcover
  let u := fun j : ↥s => j.val.val
  let a := fun (j : ↥s) (t : ℝ) => max 0 (δ - ‖v t - v (u j)‖)
  let z := fun t => ∑ j : ↥s, a j t
  have hcont (j : ↥s) : Continuous (a j) :=
    continuous_const.max (continuous_const.sub (hv.sub continuous_const).norm)
  have hz : Continuous z := continuous_finsetSum _ fun j _ => hcont j
  have ha (j : ↥s) (t : ℝ) : 0 ≤ a j t := le_max_left _ _
  have hpos (t : ℝ) (ht : t ∈ K) : 0 < z t := by
    obtain ⟨c,hc',hct⟩ := Set.mem_iUnion₂.mp (hs ht)
    let j : ↥s := ⟨c,hc'⟩
    have hlt : ‖v t - v (u j)‖ < δ := hct
    have hp : 0 < a j t := lt_max_of_lt_right (sub_pos.mpr hlt)
    exact hp.trans_le (Finset.single_le_sum (f := fun i => a i t)
      (fun i _ => ha i t) (Finset.mem_univ j))
  refine ⟨{ J := ↥s
            u := u
            w := fun j t => a j t / z t
            mem := fun j => j.val.property
            continuous := fun j => (hcont j).continuousOn.div hz.continuousOn
              (fun t ht => (hpos t ht).ne')
            nonneg := fun j t ht => div_nonneg (ha j t) (hpos t ht).le
            unity := ?_
            close := ?_ }⟩
  · intro t ht
    rw [← Finset.sum_div]
    exact div_self (hpos t ht).ne'
  · intro j t _ h
    by_contra! hlt
    have hzero : a j t = 0 := max_eq_left (sub_nonpos.mpr hlt.le)
    exact h (by rw [hzero,zero_div])

end Gap.Local
