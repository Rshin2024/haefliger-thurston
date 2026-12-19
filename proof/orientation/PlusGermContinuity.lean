import PlusGermPath

/-!
# Continuity of the chosen signs, even for noncompact families

Use a common cut over a small product neighborhood. On its short
vertical intervals the cut sign is constant for every path individually.
Local constancy in the path variable propagates from the final endpoint
back along the interval by connectedness.
-/
noncomputable section
namespace HaefligerThurston.Geometric.Plus
open scoped Topology unitInterval
open Set Filter ReadCut Metric

variable {n : ℕ} {z : Framed n} {s t : I} {r : ℝ}

lemma segment_dist (s t u : I) :
    dist (Icc.convexComb s t u) s ≤ dist t s := by
  rw [Subtype.dist_eq,Subtype.dist_eq,Icc.coe_convexComb,Real.dist_eq,Real.dist_eq]
  rw [show (1-u.val)*s.val + u.val*t.val - s.val = u.val*(t.val-s.val) by ring,
    abs_mul,abs_of_nonneg u.property.1]
  exact mul_le_of_le_one_left (abs_nonneg _) u.property.2

lemma segment_sign (z : Framed n) (s t : I) (r : ℝ)
    (h : ∀ u, LiveAt r (path z (Icc.convexComb s t u))) :
    agreesAt z t r ↔ agreesAt z s r := by
  let p := Icc.convexComb s t
  have c : Continuous p := Icc.continuous_convexComb_prod.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have e : ∀ u, agreesAt z (p u) r ↔ agreesAt z t r := by
    apply interval_all
    · simp [p]
    intro u
    filter_upwards [(c.tendsto u).eventually (agrees_near z (p u) r (h u))] with v hv
    exact iff_congr hv Iff.rfl
  simpa [p] using (e 0).symm

lemma same_vertical (h : LiveAt r (path z s)) :
    ∀ᶠ p : Framed n × I in 𝓝 (z,s), agreesAt p.1 p.2 r ↔ agreesAt p.1 s r := by
  have e : {p : Framed n × I | LiveAt r (path p.1 p.2)} ∈ 𝓝 (z,s) :=
    ((isOpen_live _ r).preimage (path_cont n)).mem_nhds h
  obtain ⟨U,hU,V,hV,g⟩ := mem_nhds_prod_iff.mp e
  obtain ⟨δ,hd,hm⟩ := Metric.mem_nhds_iff.mp hV
  filter_upwards [prod_mem_nhds hU (ball_mem_nhds s hd)] with p hp
  apply segment_sign
  intro u
  exact g (show (p.1,Icc.convexComb s p.2 u) ∈ U ×ˢ V from
    ⟨hp.1,hm (mem_ball.mpr ((segment_dist s p.2 u).trans_lt (mem_ball.mp hp.2)))⟩)

def Stable (z : Framed n) (s : I) (r : ℝ) : Prop :=
  ∀ᶠ y in 𝓝 z, agreesAt y s r ↔ agreesAt z s r

def StableAt (z : Framed n) (s : I) : Prop := ∀ r, LiveAt r (path z s) → Stable z s r

lemma change_cut (h : LiveAt r (path z s)) : StableAt z s ↔ Stable z s r := by
  refine ⟨fun g => g r h,?_⟩
  intro g a ha
  have c : Continuous (fun y : Framed n => path y s) :=
    continuous_subtype_val.snd.eval continuous_const
  have ec : ContinuousAt (fun y : Framed n => edge (G n) r a (path y s)) z :=
    (edge_continuous h ha).comp (f:=fun y : Framed n => path y s) (x:=z) c.continuousAt
  filter_upwards [g,ec.eventually (positive_near _),
    ((isOpen_live _ r).preimage c).mem_nhds h,((isOpen_live _ a).preimage c).mem_nhds ha]
    with y hy e hr he
  exact (compare_cuts y s hr he).trans
    ((iff_congr e hy).trans (compare_cuts z s h ha).symm)

lemma sign_stable (z : Framed n) : ∀ s, StableAt z s := by
  apply interval_all
  · intro r hr
    have c : Continuous (fun y : Framed n => path y 1) :=
      continuous_subtype_val.snd.eval continuous_const
    filter_upwards [((isOpen_live _ r).preimage c).mem_nhds hr] with y hy
    exact iff_of_true (agrees_end y r hy) (agrees_end z r hr)
  intro s
  obtain ⟨r,hr⟩ := exists_live _ (path z s)
  have hh : ∀ᶠ p : I × Framed n in 𝓝 (s,z), agreesAt p.2 p.1 r ↔ agreesAt p.2 s r :=
    (continuous_swap.tendsto (s,z)).eventually (same_vertical hr)
  rw [nhds_prod_eq] at hh
  have e : ∀ᶠ t in 𝓝 s, LiveAt r (path z t) :=
    ((isOpen_live _ r).preimage z.val.2.continuous).mem_nhds hr
  filter_upwards [e,hh.curry] with t ht he
  rw [change_cut ht,change_cut hr]
  constructor
  · intro g
    filter_upwards [g,he] with y hy hv
    exact hv.symm.trans (hy.trans he.self_of_nhds)
  · intro g
    filter_upwards [g,he] with y hy hv
    exact hv.trans (hy.trans he.self_of_nhds.symm)

lemma joint_sign (h : LiveAt r (path z s)) :
    ∀ᶠ p : Framed n × I in 𝓝 (z,s), agreesAt p.1 p.2 r ↔ agreesAt z s r := by
  filter_upwards [same_vertical h,(continuous_fst.tendsto (z,s)).eventually
    (sign_stable z s r h)] with q hq e
  exact hq.trans e

end HaefligerThurston.Geometric.Plus
