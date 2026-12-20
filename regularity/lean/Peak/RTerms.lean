import Peak.RAggregate
import Peak.RMass
import Peak.RPart
import Peak.RWeight

/-! A common estimate for weak tests and for the transported top derivative.
The added Lipschitz cost is charged only after division by the frequency
of each cell. -/
noncomputable section
namespace Peak
open Filter MeasureTheory
open scoped Topology ContDiff

variable {d : Shape} {N : ℕ → ℕ} {G : ∀ m, Grid d (N m)}
  {z : ∀ m, Cell d (N m) → Tone d} {W : ℕ → Weight d}
  {x : E d} {r β μ L : ℝ}

def rBlock (f : Scalar d) (b a h : D d) (v : Scalar d) (c : Scalar d)
    (t : Tone d) (W : Weight d) (i : Fin d.p) (u : CurlIndex d) (j k : I d) : Scalar d :=
  rTerm f b t i (rWeight v a h t.θ u) (fun y => c (b y)) (W t.band) j k

theorem r_sum {a h b : Maps d} {v : Weight d}
    (hL : 1 ≤ L) (hN : Tendsto N atTop atTop)
    (hG : ∀ m, GridData x r β μ L (G m)) (hz : ∀ m t, Valid (N m) (z m t))
    (hW : Slow N W) (i : Fin d.p)
    (ha : uniformD a) (hh : uniformD h) (hb : uniformD b) (hv : lip v)
    {ι : Type} [Fintype ι] (u : ι → CurlIndex d) (j k : ι → I d)
    (f : ℕ → ι → Scalar d) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ m l, ContDiff ℝ 1 (f m l))
    (hfM : ∀ m l y, ‖fderiv ℝ (f m l) y‖ ≤ M) :
    Tendsto (fun m => ∫ y, ∑ t, ∑ l, rBlock (f m l) (b m) (a m) (h m)
      (v m) ((G m).bump t) (z m t) (W m) i (u l) (j l) (k l) y) atTop (𝓝 0) := by
  obtain ⟨C,hC,hc,hcs,hcA,hcD,hmass⟩ := grid_comp_mass hb hL hG
  obtain ⟨K,hK,hw⟩ := r_weight_bound hv ha hh
  obtain ⟨η,hη,hm⟩ := hW.lip
  obtain ⟨B,hB,hb⟩ := hb
  have hC0 := zero_le_one.trans hC
  have hB0 := zero_le_one.trans hB
  let g := fun m (t : Cell d (N m)) l => rBlock (f m l) (b m) (a m) (h m)
    (v m) ((G m).bump t) (z m t) (W m) i (u l) (j l) (k l)
  refine r_aggregate hN hη (M := 4*M*K*C) (L := 2*M*K*(B+1)*C)
    (by positivity) (by positivity) hmass g ?_
  intro m t l
  obtain ⟨hwB, hwL⟩ := hw m _ (hz m t).unit (u l)
  exact r_term_bound i (j l) (k l) (hf m l) (hfM m l)
    ((hb m).1.regular.of_le (by simp)) (hb m).dist_le hM (by positivity)
    hK hC0 (hz m t) hwB hwL (hc m t) (hcs m t) (hcA m t) (hcD m t)
    (hW.bound m _) (hm m _ (hz m t).idx)

end Peak
