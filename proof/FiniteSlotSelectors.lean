import FiniteSlotNest

/-!
# Smooth disjoint binary selectors at all the gaps
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Nest
open Set Filter Topology Diagram.Grid

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} {D : Rooms I E} (T : Nest D K) {m n : ℕ}

def center (i : ℕ) := T.room (4*i+2)
def belt (i : ℕ) := closure (T.layer (4*i+2)) \ T.layer (4*i+1)
def permitted (i : ℕ) := T.layer (4*i+3) \ closure (T.layer (4*i))

lemma belt_closed (i : ℕ) : IsClosed (T.belt i) :=
  isClosed_closure.sdiff (T.room _).open_total

lemma permitted_open (i : ℕ) : IsOpen (T.permitted i) :=
  (T.room _).open_total.sdiff isClosed_closure

variable [Finite I]

lemma belt_inside (i : ℕ) : T.belt i ⊆ T.permitted i := fun _ hz =>
  ⟨T.inc (by omega : 4*i+2 < 4*i+3) hz.1,fun h => hz.2 (T.inc (by omega : 4*i < 4*i+1) h)⟩

lemma disjoint {i j : ℕ} (e : i ≠ j) : Disjoint (T.permitted i) (T.permitted j) := by
  apply Set.disjoint_left.mpr
  intro z hi hj
  rcases lt_or_gt_of_ne e with h|h
  · exact hj.2 (subset_closure (T.mono (by omega : 4*i+3 ≤ 4*j) hi.1))
  exact hi.2 (subset_closure (T.mono (by omega : 4*j+3 ≤ 4*i) hj.1))

lemma gap (i : ℕ) {x : Plot E n} (h : Outer (T.belt i) x) : Gap (T.center i).total x := by
  refine ⟨_,T.compact (4*i+1),T.inc (by omega : 4*i+1 < 4*i+2),?_⟩
  intro t z hz he
  exact h _ _ ⟨subset_closure hz,fun p => he (subset_closure p)⟩

variable [FiniteDimensional ℝ E]

lemma selector (i : ℕ) :
    ∃ w : Weight E, Trees.Good w ∧ (∀ z ∈ T.belt i, (w z).val = 1) ∧
      ∀ z ∉ T.permitted i, (w z).val = 0 := by
  obtain ⟨χ,dχ,hχ,h₁,h₀⟩ := cutoff (T.belt_closed i) (T.permitted_open i) (T.belt_inside i)
  obtain ⟨R,hR⟩ := (T.compact (4*i+3)).isBounded.subset_closedBall (0:E)
  refine ⟨fun z => ⟨χ z,hχ z⟩,⟨dχ,R,?_⟩,h₁,h₀⟩
  exact fun z hz => h₀ _ (fun h => hz.not_ge (mem_closedBall_zero_iff.mp
    (hR (subset_closure h.1))))

def selectors (m : ℕ) : Selectors E (Fin m) where
  region i := T.belt i
  weight i := (T.selector i).choose
  high i := (T.selector i).choose_spec.2.1
  low i j e z hz := (T.selector i).choose_spec.2.2 z
    (Set.disjoint_left.mp (T.disjoint (show j.val ≠ i.val from mt Fin.ext e))
      (T.belt_inside j hz))

lemma good (m : ℕ) : ∀ w ∈ (T.selectors m).weights, Trees.Good w := by
  intro w hw
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
  exact (T.selector i).choose_spec.1

lemma vanishes (i : ℕ) {z : E} (h : z ∉ D.total) :
    ∀ᶠ v in 𝓝 (0:E), ((T.selector i).choose (z+v)).val = 0 := by
  have ht : Tendsto (fun v => z+v) (𝓝 (0:E)) (𝓝 z) := by
    simpa using! (((continuous_const (y:=z)).add continuous_id).continuousAt (x:=(0:E))).tendsto
  have he : z ∉ closure (T.layer (4*i+3)) := fun hz => h (T.contained _ hz)
  filter_upwards [ht (isClosed_closure.isOpen_compl.mem_nhds he)] with v hv
  exact (T.selector i).choose_spec.2.2 _ (fun p => hv (subset_closure p.1))

lemma matching (m : ℕ) {x y : E} (hx : x ∉ D.total) (hy : y ∉ D.total) :
    ∀ w ∈ (T.selectors m).weights, Trees.Match w x y := by
  intro w hw
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
  filter_upwards [T.vanishes i hx,T.vanishes i hy] with v h k
  exact Subtype.ext (h.trans k.symm)

end HaefligerThurston.FiniteSlot.Nest
