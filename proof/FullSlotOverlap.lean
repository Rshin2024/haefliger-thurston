import FullSlotStageSlots

/-!
# A common support system for any two directions in every reserved cell

Take the actual intersection of the two strip profiles before translating
to the cell. The central-ball contraction compares it to either strip,
without an angle assumption. Disjoint assembly uses the same list of
cell indices on both sides.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Overlap
open ThinArray ThinArray.Slit Tail Tail.Bar Set Filter
open ThinArray.Sheet (E)

variable {I D J P K Q H V : Type} [Fintype J]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {n p : ℕ} {a : Weight I}

open scoped Classical

theorem gather (A B : K → Slit.Layers a V H) (e : Slit.Layers.Apart B) (hp : 0 < p)
    (h : ∀ k, Resolution ((A k).patch ∅).mark ((B k).patch ∅).mark p)
    (ha : ∀ k, Vanishes ((A k).patch ∅).mark p) (l : List K) (hl : l.Nodup) :
    Resolution ((Slit.Layers.collect A l).patch ∅).mark
      ((Slit.Layers.collect B l).patch ∅).mark p := by
  induction l with
  | nil => exact Slit.Layers.empty_resolves a V H p ∅
  | cons i l ih =>
    obtain ⟨hi,hl'⟩ := List.nodup_cons.mp hl
    have hd : Disjoint ((B i).patch ∅).mark ((Slit.Layers.collect B l).patch ∅).mark := by
      apply Region.mark_disjoint
      intro w r hr
      refine Eventually.of_forall fun j => disjoint_left.mpr ?_
      intro z hz he
      obtain ⟨k,hk,u⟩ := (Slit.Layers.collect_zone B l _ _ _ _ _).mp he
      exact disjoint_left.mp (e i k (fun f => hi (f.symm ▸ hk)) ∅ w r hr j) hz u
    rw [Slit.Layers.collect,Slit.Layers.collect]
    change Resolution (((A i).patch ∅).union _).mark (((B i).patch ∅).union _).mark p
    rw [Patch.union_mark,Patch.union_mark]
    exact DisjointComponents.transfer (h i) (ih hl') hd (ha i) hp
      ((A i).patch ∅).localize.cutoff ((B i).patch ∅).localize.cutoff

variable (R : Cells I K J) (B : H → Coordinates I (E D J P) (ℝ × Q)) (u v : H)

def piece (k : K) (u : H) := (Uniform.list B (R.room D P k) u).stage ∅

def block (a : Weight I) (k : K) : Slit.Layers a (E D J P) H :=
  let A := Patch.fromShape a ((piece R B k u).meet (piece R B k v))
  let T := A.shift (R.centerAt D P k)
  ⟨fun _ => T,fun _ => Patch.Smaller.refl _⟩

lemma block_to (hp : 0 < p) (low : Family.Low I Q p) (k : K) (t : H) (e : t = u ∨ t = v) :
    Resolution (((block R B u v a) k).patch ∅).mark ((R.block B t a k).patch ∅).mark p ∧
    Vanishes (((block R B u v a) k).patch ∅).mark p := by
  let U := piece R B k u
  let V := piece R B k v
  let T := piece R B k t
  let W := R.centerAt D P k
  have hu : U.Resolved a p := Uniform.stage_resolved _ _ _ _ hp low _
  have ht : T.Resolved a p := Uniform.stage_resolved _ _ _ _ hp low _
  have he : (U.meet V).mark a ≤ T.mark a := by
    rw [Shape.mark_meet]
    rcases e with rfl|rfl
    · exact inf_le_left
    exact inf_le_right
  have h : Resolution ((U.meet V).mark a) (T.mark a) p :=
    ⟨he,ht.self.lower,(hu V).map_larger ht.self he⟩
  have h₀ : Resolution ((U.meet V).mark a) ((U.meet V).mark a) p :=
    ⟨le_rfl,(hu V).lower,(hu V).map_larger (hu V) le_rfl⟩
  exact ⟨Translation.resolve W (U:=Patch.fromShape a (U.meet V))
    (V:=Patch.fromShape a T) h,
    (Translation.resolve W (U:=Patch.fromShape a (U.meet V))
      (V:=Patch.fromShape a (U.meet V)) h₀).lower⟩

variable [Fintype K]

def common (a : Weight I) := Slit.Layers.total (block R B u v a)

theorem to_strip (hp : 0 < p) (low : Family.Low I Q p) (t : H) (e : t = u ∨ t = v) :
    Resolution ((common R B u v a).patch ∅).mark ((R.layers B t a).patch ∅).mark p :=
  gather _ _ (R.separate B t a) hp (fun k => (block_to R B u v hp low k t e).1)
    (fun k => (block_to R B u v hp low k t e).2) _ (Finset.nodup_toList _)

end HaefligerThurston.FiniteSlot.Overlap
