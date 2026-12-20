import FirstOrder.LGlue
import FirstOrder.LTemplateData

/-!
# Simultaneous disjoint motions in a family of rows

The global cofinite estimate is used twice. Its restriction to each row
gives differentiability at accumulation points, and projecting the finite
exceptional set to the row indices gives uniform decay across rows.
-/
noncomputable section
namespace HTFirst.Local
open FiniteTransport Filter Metric
open scoped ContDiff Topology

theorem gather {n : ℕ} {I T : Type} (active : I → T → Prop)
    (c : I → T → E n) (B : I → T → ℝ) (f : I → T → Field n)
    (sep : ∀ i, Pairwise (fun s t => active i s → active i t →
      Disjoint (closedBall (c i s) (B i s)) (closedBall (c i t) (B i t))))
    (bound : ∀ i t, active i t → ‖c i t‖ + B i t ≤ 2)
    (reg : ∀ i t, active i t → ContDiff ℝ 1 (f i t))
    (fixed : ∀ i t, active i t → ∀ x, f i t (0,x) = 0)
    (outside : ∀ i t, active i t → ∀ s x, x ∉ closedBall (c i t) (B i t) → f i t (s,x) = 0)
    (size : ∀ i t, active i t → Jets (f i t) (1/2))
    (small : ∀ ε : ℝ, 0 < ε → ∀ᶠ z : I × T in cofinite,
      active z.1 z.2 → Jets (f z.1 z.2) ε) :
    ∃ U : Move n I, ∀ i t, active i t → ∀ s x, x ∈ closedBall (c i t) (B i t) →
      U.f i (s,x) = f i t (s,x) := by
  let J (i : I) := {t : T // active i t}
  let F (i : I) (t : J i) := f i t.val
  let S (i : I) (t : J i) : Set (ℝ × E n) :=
    Prod.snd ⁻¹' closedBall (c i t.val) (B i t.val)
  have hclosed (i : I) (t : J i) : IsClosed (S i t) :=
    isClosed_closedBall.preimage continuous_snd
  have hdisj (i : I) : Pairwise (fun s t => Disjoint (S i s) (S i t)) := by
    intro s t hst
    have h := sep i (show s.val ≠ t.val from fun e => hst (Subtype.ext e)) s.property t.property
    exact Set.disjoint_left.mpr fun _ hs ht => Set.disjoint_left.mp h hs ht
  have hoff (i : I) (t : J i) (p : ℝ × E n) (hp : p ∉ S i t) : F i t p = 0 :=
    outside i t.val t.property p.1 p.2 hp
  have hrow (i : I) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ t in cofinite, Jets (F i t) ε := by
    have he : Tendsto (fun t : J i => (i,t.val)) cofinite cofinite :=
      Function.Injective.tendsto_cofinite (fun _ _ h => Subtype.ext (congrArg Prod.snd h))
    exact (he.eventually (small ε hε)).mono fun t ht => ht t.property
  have hg (i : I) := gluing (F i) (S i) (hclosed i) (hdisj i)
    (fun t => reg i t.val t.property) (hoff i) (hrow i)
  let u (i : I) := glue (F i)
  have hjets (i : I) (ε : ℝ) (hε : 0 < ε)
      (h : ∀ t : J i, Jets (F i t) ε) : Jets (u i) ε := by
    intro p
    by_cases hp : ∃ t, p ∈ S i t
    · obtain ⟨t,ht⟩ := hp
      obtain ⟨hv,hd⟩ := (hg i).2.1 t p ht
      unfold u
      rw [hv,hd]
      exact h t p
    · obtain ⟨hv,hd⟩ := (hg i).2.2 p (not_exists.mp hp)
      unfold u
      rw [hv,hd,norm_zero,norm_zero]
      exact ⟨hε.le,hε.le⟩
  have hdecay (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in cofinite, Jets (u i) ε := by
    have he := (eventually_cofinite.mp (small ε hε)).image Prod.fst
    apply eventually_cofinite.mpr
    apply he.subset
    intro i hi
    by_contra ho
    apply hi
    apply hjets i ε hε
    intro t
    by_contra ht
    exact ho ⟨(i,t.val),fun h => ht (h t.property),rfl⟩
  have hsupp (i : I) : ∃ R : ℝ, ∀ s x, R < ‖x‖ → u i (s,x) = 0 := by
    refine ⟨2, ?_⟩
    intro s x hx
    apply ((hg i).2.2 (s,x) _).1
    intro t ht
    have hd := mem_closedBall.mp (show x ∈ closedBall (c i t.val) (B i t.val) from ht)
    rw [dist_eq_norm] at hd
    exact hx.not_ge ((norm_le_norm_sub_add x (c i t.val)).trans
      ((add_le_add_left hd _).trans (by rw [add_comm]; exact bound i _ t.property)))
  have hstart (i : I) (x : E n) : u i (0,x) = 0 := by
    by_cases h : ∃ t, (0,x) ∈ S i t
    · obtain ⟨t,ht⟩ := h
      exact ((hg i).2.1 t (0,x) ht).1.trans (fixed i _ t.property x)
    · exact ((hg i).2.2 (0,x) (not_exists.mp h)).1
  exact ⟨⟨u,fun i => (hg i).1,fun i => hjets i _ (by norm_num)
    (fun t => size i _ t.property),hdecay,hsupp,hstart⟩,
    fun i t ht s x hx => ((hg i).2.1 ⟨t,ht⟩ (s,x) hx).1⟩

end HTFirst.Local

