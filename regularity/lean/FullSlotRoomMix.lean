import FullSlotRoomEntry

/-!
# Mixing two compact plots according to a single chamber
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Rooms
open Set
open AffinePlot (Point)
variable {E K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} (R : Rooms K E) (c : K) {x y : Plot E n}
  (hx : Inner R.total x) (hy : Inner R.total y)

omit [FiniteDimensional ℝ E] in
include hx in
lemma gap : Gap (R.cell c) x := by
  obtain ⟨L,hl,e,q⟩ := hx
  exact ⟨_,hl.inter_right (isClosed_closure (s:=R.cell c)),
    (inter_subset_inter e (Subset.refl _)).trans (R.edge c),
    fun t z hz he => q t z (fun h => he ⟨h,subset_closure hz⟩)⟩

def mix := join ((R.gap c hx).first (R.opened c)) ((R.gap c hy).second (R.opened c))

lemma mix_in (t : Point n) {z : E} (h : z ∈ R.cell c) :
    (R.mix c hx hy).val t z = x.val t z := by
  rw [mix,join_in _ ((R.gap c hy).outer _) t h,(R.gap c hx).first_in _ _ h]

lemma mix_out (t : Point n) {z : E} (h : z ∉ R.cell c) :
    (R.mix c hx hy).val t z = y.val t z := by
  rw [mix,join_out ((R.gap c hx).inner _) ((R.gap c hy).outer _) t h,
    (R.gap c hy).second_out _ _ h]

lemma mix_inner : Inner R.total (R.mix c hx hy) := by
  have hf := ((R.gap c hx).inner (R.opened c)).mono (R.into c)
  have hg : Inner R.total ((R.gap c hy).second (R.opened c)) := by
    obtain ⟨L,hl,e,q⟩ := show Inner R.total y from hy
    refine ⟨L,hl,e,?_⟩
    intro t z hz
    by_cases h : z ∈ R.cell c
    · exact (R.gap c hy).outer (R.opened c) t z h
    rw [(R.gap c hy).second_out _ _ h,q t z hz]
  exact (Interior.gluing hf hg).mono (union_subset (Subset.refl _) (Subset.refl _))

lemma mix_base : Inner (R.cell c) (R.mix c hx (inner_base R.total)) := by
  have e : R.mix c hx (inner_base R.total) = (R.gap c hx).first (R.opened c) := by
    apply Plot.ext
    intro t
    apply Equiv.ext
    intro z
    by_cases h : z ∈ R.cell c
    · rw [R.mix_in _ _ _ t h,(R.gap c hx).first_in _ _ h]
    rw [R.mix_out _ _ _ t h,(R.gap c hx).first_out _ _ h]
    rfl
  rw [e]
  exact (R.gap c hx).inner _

end HaefligerThurston.FiniteSlot.Rooms
