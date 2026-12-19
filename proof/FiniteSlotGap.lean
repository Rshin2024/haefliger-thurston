import FiniteSlotExtend

/-!
# Gaps from the inside

A plot has a gap in U if its motion on U is confined to a compact
subset of U. It need not be stationary just beyond U. The normalized
trajectories cannot leave U since the plot fixes its inner collar.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Rapid Set Metric Topology Filter
open AffinePlot (Point Param domain last bary)
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n m : ℕ} {K U V : Set E} {x y : Plot E n} {z : E}

def Quiet (K U : Set E) (x : Plot E n) :=
  ∀ t, ∀ z ∈ U, z ∉ K → x.val t z = z

def Gap (U : Set E) (x : Plot E n) :=
  ∃ K : Set E, IsCompact K ∧ K ⊆ U ∧ Quiet K U x

def Inner (U : Set E) (x : Plot E n) :=
  ∃ K : Set E, IsCompact K ∧ K ⊆ U ∧ ∀ t, ∀ z ∉ K, x.val t z = z

def Outer (U : Set E) (x : Plot E n) :=
  ∀ t, ∀ z ∈ U, x.val t z = z

lemma Quiet.pull (h : Quiet K U x) (v : Fin (m+1) → Point n) : Quiet K U (x.pull v) := by
  intro t z hz he
  rw [Plot.pull_apply]
  change x.val (bary v t) ((x.val (v (Fin.last m))).symm z) = _
  rw [(x.val _).symm_apply_eq.mpr (h _ _ hz he).symm,h _ _ hz he]

lemma Gap.pull (h : Gap U x) (v : Fin (m+1) → Point n) : Gap U (x.pull v) := by
  obtain ⟨K,hk,e,p⟩ := h
  exact ⟨K,hk,e,p.pull v⟩

lemma Inner.pull (h : Inner U x) (v : Fin (m+1) → Point n) : Inner U (x.pull v) := by
  obtain ⟨K,hk,e,p⟩ := h
  have hp : Quiet K univ x := fun t z _ => p t z
  exact ⟨K,hk,e,fun t z => hp.pull v t z (mem_univ _)⟩

lemma Outer.pull (h : Outer U x) (v : Fin (m+1) → Point n) : Outer U (x.pull v) := by
  have hp : Quiet ∅ U x := fun t z hz _ => h t z hz
  exact fun t z hz => hp.pull v t z hz (notMem_empty _)

lemma Inner.outer (h : Inner U x) : Outer Uᶜ x := by
  obtain ⟨K,_,e,p⟩ := h
  exact fun t z hz => p t z (mt (@e z) hz)

lemma Outer.of_align (h : ∀ z ∈ U, Align x.val Plot.base.val z z) : Outer U x :=
  fun t z hz => fixed_of_align (h z hz) t

lemma Outer.align (h : Outer U x) (hz : U ∈ 𝓝 z) : Align x.val Plot.base.val z z := by
  intro s
  refine ⟨1,?_⟩
  have ht : Tendsto (fun v : Point n × E => z+v.2) (𝓝 (s,0)) (𝓝 z) := by
    simpa only [Pi.add_apply,add_zero] using!
      (((continuous_const (y:=z)).add continuous_snd).continuousAt (x:=(s,(0:E)))).tendsto
  filter_upwards [ht hz] with w hw
  exact (x.val w.1).symm_apply_eq.mpr (h _ _ hw).symm

lemma Quiet.stays (h : Quiet K U x) (hk : IsCompact K) (hu : IsOpen U) (e : K ⊆ U)
    (hz : z ∈ U) (t : Point n) : x.val t z ∈ U := by
  by_cases ha : z ∈ K
  · let f := fun s => x.val s z
    have hf : Continuous f := x.valid.continuous.comp (continuous_id.prodMk continuous_const)
    have hs : f ⁻¹' U = f ⁻¹' K := by
      apply Subset.antisymm _ (preimage_mono e)
      intro s hs
      by_contra hn
      have he : z = f s := (x.val s).injective (h s (f s) hs hn).symm
      exact hn (show f s ∈ K from he ▸ ha)
    have hc : IsClopen (f ⁻¹' U) := ⟨hs.symm ▸ hk.isClosed.preimage hf,hu.preimage hf⟩
    have : PreconnectedSpace (Point n) :=
      isPreconnected_iff_preconnectedSpace.mp (convex_stdSimplex ℝ (Fin (n+1))).isPreconnected
    have he : last n ∈ f ⁻¹' U := by change x.val _ _ ∈ U;rw [x.based];exact hz
    exact (show t ∈ f ⁻¹' U by rw [hc.eq_univ ⟨_,he⟩];exact mem_univ _)
  rwa [h t z hz ha]

lemma Gap.stays (h : Gap U x) (hu : IsOpen U) (hz : z ∈ U) (t : Point n) :
    x.val t z ∈ U := by
  obtain ⟨_,hk,e,hx⟩ := h
  exact hx.stays hk hu e hz t

lemma Gap.inverse (h : Gap U x) (hu : IsOpen U) (hz : z ∈ U) (t : Point n) :
    (x.val t).symm z ∈ U := by
  let y : Plot E n := ⟨x.val⁻¹,x.valid.inv,by rw [Pi.inv_apply,x.based,inv_one]⟩
  have g : Gap U y := by
    obtain ⟨K,hk,e,hx⟩ := h
    exact ⟨K,hk,e,fun s w hw he => (x.val s).symm_apply_eq.mpr (hx s w hw he).symm⟩
  exact g.stays hu hz t

lemma Gap.agree (h : Gap U x) (hu : IsOpen U)
    (e : ∀ z ∈ U, Align x.val y.val z z) (t : Point n) (hz : z ∈ U) : y.val t z = x.val t z :=
  trajectory_zero z (fun s => e _ (h.stays hu hz s)) t

end HaefligerThurston.FiniteSlot
