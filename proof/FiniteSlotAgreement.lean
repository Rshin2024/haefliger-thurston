import FiniteSlotSplit

/-!
# Mark and sheet observations on an inner--outer product
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Set Topology Filter
open AffinePlot (Point last bary)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n m : ℕ} {U V S : Set E} {x y a b : Plot E n} {z : E}

def Look (U : Set E) (x y : Plot E n) := ∀ z ∈ U, Align x.val y.val z z

lemma Look.equiv (U : Set E) : Equivalence (Look (n:=n) U) :=
  ⟨fun _ _ _ => Align.refl _ _,fun h z hz => (h z hz).symm,
    fun h k z hz => (h z hz).trans (k z hz)⟩

lemma local_inverse {u : Set E} (hz : u ∈ 𝓝 z)
    (h : ∀ t, ∀ w ∈ u, (x.val t).symm w = (y.val t).symm w) :
    Align x.val y.val z z := by
  intro s
  refine ⟨1,?_⟩
  have ht : Tendsto (fun v : Point n × E => z+v.2) (𝓝 (s,0)) (𝓝 z) := by
    simpa only [Pi.add_apply,add_zero] using!
      (((continuous_const (y:=z)).add continuous_snd).continuousAt (x:=(s,(0:E)))).tendsto
  filter_upwards [ht hz] with w hw
  exact h _ _ hw

lemma near_outside (h : Inner U x) (a : Plot E n) (hz : z ∉ U) :
    Align (join x a).val a.val z z := by
  obtain ⟨K,hk,e,q⟩ := h
  apply local_inverse (hk.isClosed.isOpen_compl.mem_nhds (mt (@e z) hz))
  intro t w hw
  change (a.val t).symm ((x.val t).symm w) = (a.val t).symm w
  rw [(x.val t).symm_apply_eq.mpr (q t w hw).symm]

lemma near_inside (hu : IsOpen U) (h : Inner U x) (k : Outer U a) (hz : z ∈ U) :
    Align (join x a).val x.val z z := by
  apply local_inverse (hu.mem_nhds hz)
  intro t w hw
  exact k.inverse (h.gap.inverse hu hw t) t

lemma outer_exterior_eq (h : Outer U a) (k : Outer U b) (e : Look Uᶜ a b) : a = b := by
  apply Plot.ext
  intro t
  apply Equiv.ext
  intro z
  by_cases hz : z ∈ U
  · rw [h _ _ hz,k _ _ hz]
  exact (trajectory_zero (u:=a) (v:=b) z (fun s => e _ (h.outside hz s)) t).symm

lemma join_exterior (h : Inner U x) (k : Outer U a) (f : Inner U y) (g : Outer U b) :
    Look Uᶜ (join x a) (join y b) ↔ a = b := by
  constructor
  · intro e
    exact outer_exterior_eq k g (fun z hz =>
      ((near_outside h a hz).symm.trans (e z hz)).trans (near_outside f b hz))
  rintro rfl z hz
  exact (near_outside h a hz).trans (near_outside f a hz).symm

lemma join_sheet (hu : IsOpen U) (e : U ⊆ S) (h : Inner U x) (k : Outer U a)
    (f : Inner U y) (g : Outer U b) :
    Look S (join x a) (join y b) ↔ x = y ∧ Look S a b := by
  constructor
  · intro l
    constructor
    · apply Plot.ext
      intro t
      apply Equiv.ext
      intro z
      by_cases hz : z ∈ U
      · rw [← join_in x k t hz,← join_in y g t hz]
        exact ((join_gap h k).agree hu (fun w hw => l w (e hw)) t hz).symm
      rw [h.outer t z hz,f.outer t z hz]
    intro z hz
    by_cases he : z ∈ U
    · exact (k.align (hu.mem_nhds he)).trans (g.align (hu.mem_nhds he)).symm
    exact ((near_outside h a he).symm.trans (l z hz)).trans (near_outside f b he)
  rintro ⟨rfl,l⟩ z hz
  by_cases he : z ∈ U
  · exact (near_inside hu h k he).trans (near_inside hu h g he).symm
  exact ((near_outside h a he).trans (l z hz)).trans (near_outside h b he).symm

variable [FiniteDimensional ℝ E]

namespace Gap

lemma first_join (h : Inner U x) (k : Outer U a) (hu : IsOpen U) :
    (join_gap h k).first hu = x := by
  apply Plot.ext
  intro t
  apply Equiv.ext
  intro z
  by_cases hz : z ∈ U
  · rw [first_in _ hu t hz,join_in _ k t hz]
  rw [first_out _ hu t hz,h.outer _ _ hz]

lemma second_join (h : Inner U x) (k : Outer U a) (hu : IsOpen U) :
    (join_gap h k).second hu = a := by
  apply Plot.ext
  intro t
  apply Equiv.ext
  intro z
  by_cases hz : z ∈ U
  · rw [(join_gap h k).outer hu t z hz,k _ _ hz]
  rw [second_out _ hu t hz,join_out h k t hz]

lemma components_congr (h : Gap U x) (k : Gap U y) (hu : IsOpen U) (e : x = y) :
    h.first hu = k.first hu ∧ h.second hu = k.second hu := by
  subst y
  exact ⟨rfl,rfl⟩

lemma first_pull (h : Gap U x) (hu : IsOpen U) (v : Fin (m+1) → Point n) :
    (h.pull v).first hu = (h.first hu).pull v := by
  have e := first_join ((h.inner hu).pull v) ((h.outer hu).pull v) hu
  refine Eq.trans (components_congr _ _ hu ?_).1 e
  rw [← join_pull (h.inner hu) (h.outer hu),h.reconstruct]

lemma second_pull (h : Gap U x) (hu : IsOpen U) (v : Fin (m+1) → Point n) :
    (h.pull v).second hu = (h.second hu).pull v := by
  have e := second_join ((h.inner hu).pull v) ((h.outer hu).pull v) hu
  refine Eq.trans (components_congr _ _ hu ?_).2 e
  rw [← join_pull (h.inner hu) (h.outer hu),h.reconstruct]

end Gap
end HaefligerThurston.FiniteSlot
