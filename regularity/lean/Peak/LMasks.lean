import Peak.LCtrl
import Peak.LThreshold
import Peak.LMass
import Peak.LFormLip
import Peak.LTemplate

/-!
# Finite simultaneous masks for an arbitrary finite set of actors

All labels and the template costs are fixed for the whole sequence.
The lower bound on their total mass is independent of the actors.
-/
noncomputable section
namespace Peak
open Filter Layer
open scoped Classical Topology

variable {d : Shape} {ι : Type} [Fintype ι]

private theorem cont_of_slow {N : ℕ → ℕ} {W : ℕ → Weight d}
    (h : Slow N W) (m : ℕ) (k : Fin (N m)) : Continuous (W m k.val) := by
  obtain ⟨η,_,he⟩ := h.lip
  let C := η m * band (N m) k.val
  have hl : LipschitzWith ⟨max 0 C,le_max_left _ _⟩ (W m k.val) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq]
    exact (he m _ k.isLt x y).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  exact hl.continuous

theorem masks_exists (A : ι → Maps d) (hA : ∀ i, uniformD (A i))
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (G : ∀ m, Grid d (N m))
    {x : E d} {r δ β a L : ℝ} {ε : ℕ → ℝ}
    (hL : 1 ≤ L) (hg : ∀ m, GridOK x r δ β (ε m) a L (G m)) :
    Nonempty (Masks A N G (a^2 * β / (4 * (d.p:ℝ)))) := by
  obtain ⟨C,q,hC,ctrl,lower⟩ := uniform_actors A hA
  obtain ⟨K,hK,ht⟩ := template d ι q C hC
  let f (m : ℕ) (i : ι) := A i m
  let w (l : Key ι q) (m : ℕ) := mask (G m) (f m) l
  have hf (l : Key ι q) (m : ℕ) : Form (G m) K (Fintype.card ι) (w l m) :=
    ht (G m) (f m) (fun i => ctrl i m) l
  have hs (l : Key ι q) : Slow N (w l) :=
    form_slow hN hK hL (fun m => (hg m).toGridData.total_lip) (hf l)
      (fun m => mask_abs (G m) (f m) l)
  have same : ∀ᶠ m in atTop, ∀ (l l' : Key ι q) k y y',
      band (N m) k * dist y y' ≤ 1 → w l m k y ≠ 0 → w l' m k y' ≠ 0 →
        rep l.1 = rep l'.1 := by
    obtain ⟨B,hB⟩ := exists_nat_ge C
    filter_upwards [hN.eventually (eventually_ge_atTop B)] with m hm
    intro l l' k y y' hy hw hw'
    have e : C + 1 ≤ (N m:ℝ) + 1 := add_le_add_left (hB.trans (Nat.cast_le.mpr hm)) _
    exact agree (f:=f m) (fun i => ctrl i m) e hy (mask_gates hw) (mask_gates hw')
  have mass : ∀ᶠ m in atTop,
      a^2 * β / (4 * (d.p:ℝ)) ≤ ∑ l : Key ι q, (G m).mass (w l m) := by
    filter_upwards [hN.eventually (eventually_ge_atTop (2 * (Fintype.card (ι × ι) * 3) + 1))]
      with m hm
    have hn : 0 < N m := Nat.lt_of_succ_le (le_trans (Nat.succ_pos _) hm)
    exact mass_lower (hg m) hn (fun l => w l m) (fun l => cont_of_slow (hs l) m)
      (fun y => mask_avg (G m) (f m) hn (Nat.le_of_succ_le hm)
        (fun i => lower i m) y ((hg m).toGridData.total_le y))
  refine ⟨{
    L := Key ι q
    fin := inferInstance
    w := w
    rep := fun l => rep l.1
    t := fun l i => threshold d (l.2 i).val
    J := Fintype.card ι
    C := K
    one := hK
    form := hf
    slow := hs
    nonneg := fun l m k y => (mask_mem (G m) (f m) l k y).1
    sum := fun m k y => sum_le q (fun i => jac (A i m) y)
      (input (N m) k (f m) y) ((G m).total y)
    floor := fun _ _ _ _ hw => mask_floor hw
    pos := fun _ _ => threshold_pos _ _
    le := fun _ _ => threshold_le _ _
    small := fun _ i _ _ _ hw => mask_low i hw
    large := fun _ i _ _ _ hw => mask_high i hw
    idem := fun l i => rep_idem l.1 i
    near := fun _ _ _ _ _ _ hw e => Layer.near (mask_gates hw) e
    far := fun _ _ _ _ _ _ hw e => Layer.far (mask_gates hw) e
    agree := same
    mass := mass }⟩

#print axioms masks_exists

end Peak
