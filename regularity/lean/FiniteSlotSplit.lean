import FiniteSlotInside

/-!
# Splitting a plot into the inner and outer fields
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Rapid Set Topology Filter
open AffinePlot (Point last bary)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n m : ℕ} {K U V : Set E} {x y : Plot E n} {z : E}

lemma Inner.gap (h : Inner U x) : Gap U x := by
  obtain ⟨K,hk,e,q⟩ := h
  exact ⟨K,hk,e,fun t z _ => q t z⟩

lemma Inner.mono (h : Inner U x) (e : U ⊆ V) : Inner V x := by
  obtain ⟨K,hk,s,q⟩ := h
  exact ⟨K,hk,s.trans e,q⟩

lemma Outer.gap (h : Outer U x) : Gap U x :=
  ⟨∅,isCompact_empty,empty_subset _,fun t z hz _ => h t z hz⟩

lemma Outer.inverse (h : Outer U x) (hz : z ∈ U) (t : Point n) :
    (x.val t).symm z = z := (x.val t).symm_apply_eq.mpr (h _ z hz).symm

lemma Outer.outside (h : Outer U x) (hz : z ∉ U) (t : Point n) :
    x.val t z ∉ U :=
  fun e => hz (show z ∈ U from ((x.val t).injective (h _ _ e)) ▸ e)

lemma Gap.outside (h : Gap U x) (hu : IsOpen U) (hz : z ∉ U) (t : Point n) :
    x.val t z ∉ U := by
  intro e
  exact hz (by simpa using h.inverse hu e t)

def join (x y : Plot E n) : Plot E n where
  val := x.val * y.val
  valid := x.valid.mul y.valid
  based := by rw [Pi.mul_apply,x.based,y.based,one_mul]

lemma join_in (x : Plot E n) (h : Outer U y) (t : Point n) (hz : z ∈ U) :
    (join x y).val t z = x.val t z := by
  change x.val t (y.val t z) = _
  rw [h _ _ hz]

lemma join_out (h : Inner U x) (k : Outer U y) (t : Point n) (hz : z ∉ U) :
    (join x y).val t z = y.val t z := h.outer _ _ (k.outside hz t)

lemma join_gap (h : Inner U x) (k : Outer U y) : Gap U (join x y) := by
  obtain ⟨K,hk,e,q⟩ := h.gap
  exact ⟨K,hk,e,fun t z hz he => (join_in x k t hz).trans (q t z hz he)⟩

lemma join_pull (h : Inner U x) (k : Outer U y) (v : Fin (m+1) → Point n) :
    (join x y).pull v = join (x.pull v) (y.pull v) := by
  apply Plot.ext
  intro t
  rw [Plot.pull_apply]
  change x.val _ * y.val _ * (x.val _ * y.val _)⁻¹ = (x.pull v).val t * (y.pull v).val t
  rw [Plot.pull_apply,Plot.pull_apply,mul_inv_rev]
  have e (s t : Point n) : Commute (x.val s) (y.val t) := by
    apply Equiv.ext
    intro z
    change x.val s (y.val t z) = y.val t (x.val s z)
    by_cases hz : z ∈ U
    · rw [k _ _ hz,k _ _ (show x.val s z ∈ U from by
        by_contra hn;exact hn (by rw [(x.val s).injective (h.outer s _ hn)];exact hz))]
    rw [h.outer _ _ (k.outside hz t),h.outer _ _ hz]
  have c := ((e (v (Fin.last m)) (bary v t)).inv_left.mul_right
    (e (v (Fin.last m)) (v (Fin.last m))).inv_left.inv_right).eq
  simp only [mul_assoc]
  rw [← mul_assoc _ (y.val _ )⁻¹,← c]

variable [FiniteDimensional ℝ E]

namespace Gap

def first (h : Gap U x) (hu : IsOpen U) : Plot E n := ofCompact (h.compact hu).choose

lemma first_eq (h : Gap U x) (hu : IsOpen U) (t : Point n) :
    (h.first hu).val t = h.restrict hu t := (h.compact hu).choose_spec t

lemma first_in (h : Gap U x) (hu : IsOpen U) (t : Point n) (hz : z ∈ U) :
    (h.first hu).val t z = x.val t z := by rw [h.first_eq];exact trim_in _ hz

lemma first_out (h : Gap U x) (hu : IsOpen U) (t : Point n) (hz : z ∉ U) :
    (h.first hu).val t z = z := by rw [h.first_eq];exact trim_out _ hz

lemma inner (h : Gap U x) (hu : IsOpen U) : Inner U (h.first hu) := by
  obtain ⟨K,hk,e,q⟩ := show Gap U x from h
  refine ⟨K,hk,e,?_⟩
  intro t z hz
  rw [h.first_eq]
  exact q.trim t hz

def second (h : Gap U x) (hu : IsOpen U) : Plot E n where
  val := (h.first hu).val⁻¹ * x.val
  valid := (h.first hu).valid.inv.mul x.valid
  based := by rw [Pi.mul_apply,Pi.inv_apply,(h.first hu).based,x.based,inv_one,one_mul]

lemma outer (h : Gap U x) (hu : IsOpen U) : Outer U (h.second hu) := by
  intro t z hz
  change ((h.first hu).val t).symm (x.val t z) = _
  exact ((h.first hu).val t).symm_apply_eq.mpr (h.first_in hu t hz).symm

theorem reconstruct (h : Gap U x) (hu : IsOpen U) : join (h.first hu) (h.second hu) = x :=
  Plot.ext fun _ => mul_inv_cancel_left _ _

lemma second_out (h : Gap U x) (hu : IsOpen U) (t : Point n) (hz : z ∉ U) :
    (h.second hu).val t z = x.val t z := by
  rw [← join_out (h.inner hu) (h.outer hu) t hz,h.reconstruct]

end Gap
end HaefligerThurston.FiniteSlot
