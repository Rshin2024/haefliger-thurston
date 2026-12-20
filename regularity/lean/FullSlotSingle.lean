import FullSlotCompactTransfer

/-!
# Comparison on the kernel of clearing one coordinate

The compact product splits off its first axis by the ordinary mixed
homotopy. Its only possible surviving summand thus coincides with
the compact model in the calculation for noncompact backgrounds.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Full
open Placement.Linear (Model ordinary)
open Placement.Linear.Model Refinement Set Filter FreeAbelianGroup Assembly
open ThinArray.Slit (Included into)

variable {M : Model} {A : Action M} {I E B J W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n p : ℕ}
  {D : Full I E B J A} {z : Col W D.model}

lemma clear_target (s : Finset I) (h : z ∈ (tensor W D.tests.compact.target).fit n) :
    (D.clear s).linear.comp z ∈ (tensor W D.tests.compact.target).fit n :=
  target_fit.mpr ((D.keeps s).fit (target_fit.mp h))

lemma clear_source (s : Finset I) (h : z ∈ (tensor W D.tests.compact.source).fit n) :
    (D.clear s).linear.comp z ∈ (tensor W D.tests.compact.source).fit n := by
  intro w
  apply D.tests.compact.map_source D.tests.compact (D.clear s) _ (h w)
  intro x e
  have he := (D.keeps s).compact e
  rwa [(D.clear s).based] at he

lemma split_bound (i : I) (h : z ∈ (tensor W D.tests.compact.target).C.bounds n)
    (he : (D.clear {i}).linear.comp z = 0) :
    (D.split i).linear.comp z ∈ (D.single W i).C.bounds n := by
  obtain ⟨v,hv,ev⟩ := h
  change D.model.d.comp v = z at ev
  let y := v - (D.clear {i}).linear.comp v
  have hy : y ∈ (tensor W D.tests.compact.target).fit (n+1) :=
    AddSubgroup.sub_mem _ hv (clear_target _ hv)
  have ey : D.model.d.comp y = z := by
    rw [show y = v-_ from rfl,AddMonoidHom.comp_sub,D.clear_comp_d,ev,he,sub_zero]
  refine ⟨_,split_target hy i (clear_diff i v),?_⟩
  apply AddMonoidHom.ext
  intro w
  exact ((D.split i).commute (y w)).trans (congrArg (D.split i).linear (DFunLike.congr_fun ey w))

variable [FiniteDimensional ℝ E] [Finite W] [Finite B] [Finite J]

lemma single_onto (low : Basis.AcyclicBelow (ordinary E).complex p)
    (tail : ∀ k, 0 < k → k < p → D.tail.Fills k)
    (hn : n ≤ p) (hz : z ∈ (tensor W D.tests.compact.target).C.cycles n)
    (i : I) (he : (D.clear {i}).linear.comp z = 0) :
    ∃ x ∈ (tensor W D.tests.compact.source).C.cycles n,
      x-z ∈ (tensor W D.tests.compact.target).C.bounds n := by
  have h : (D.split i).linear.comp z ∈ (D.single W i).C.cycles n :=
    ⟨split_target hz.1 i he,((push W (D.split i)).onCycles n
      ⟨(tensor W D.tests.compact.target).small _ hz.1,hz.2⟩).2⟩
  obtain ⟨u,hu,eu⟩ := (single_comparison low tail i).onto hn h
  obtain ⟨x,hx,rfl⟩ := unsplit_source i (n:=n) (v:=u) (Test.core_support _ hu.1)
  refine ⟨x,⟨hx,push_injective W (D.split_inj i) ?_⟩,unsplit_target (i:=i) ?_⟩
  · rw [map_zero]
    exact ((push W (D.split i)).commute _ _ ((tensor W D.tests.compact.source).small _ hx)).symm.trans hu.2
  rw [AddMonoidHom.comp_sub]
  exact eu

lemma single_injective (low : Basis.AcyclicBelow (ordinary E).complex p)
    (tail : ∀ k, 0 < k → k < p → D.tail.Fills k)
    (hn : n ≤ p) (hz : z ∈ (tensor W D.tests.compact.source).C.cycles n)
    (hb : z ∈ (tensor W D.tests.compact.target).C.bounds n)
    (i : I) (he : (D.clear {i}).linear.comp z = 0) :
    z ∈ (tensor W D.tests.compact.source).C.bounds n := by
  cases n with
  | zero =>
    rw [columns_zero _ _ z ((tensor W D.tests.compact.source).small _ hz.1)]
    exact AddSubgroup.zero_mem _
  | succ n =>
    have h := split_bound i hb he
    let y := (D.split i).linear.comp z
    have g := (D.single W i).C.bounds_le _ h
    have hd : (slots E (D.others i).model).d.comp y = 0 := g.2
    have hg (w) := ((D.oneSlot i).mem _).mp g.1 |>.2.2.1 w
    obtain ⟨x,hx,v,hv,ev,e⟩ := Test.split_axis (T:=(D.rest i).compact)
      ((D.room i).low (p:=n+1) (fun k a b => low k a (b.trans_le hn))) (split_source i hz.1)
      hd (fun w => ((D.drop_iff i).mp (hg w)).2)
    have k : x ∈ (D.single W i).C.bounds (n+1) := by
      have h₁ : y-x ∈ (D.single W i).C.bounds (n+1) := ⟨_,active_single i hv ev,e⟩
      exact (sub_sub_cancel y x) ▸ AddSubgroup.sub_mem _ h h₁
    have k₀ := (single_comparison low tail i).inject hn
      ⟨hx,((D.single W i).C.bounds_le _ k).2⟩ k
    obtain ⟨u,hu,eu⟩ := k₀
    apply unsplit_source_bounds i
    refine ⟨v+u,AddSubgroup.add_mem _ hv (Test.core_support _ hu),?_⟩
    let Z := columns W (slots E (D.others i).model)
    change Z.d v = y-x at e
    change Z.d u = x at eu
    change Z.d (v+u) = y
    rw [map_add,e,eu,sub_add_cancel]

end HaefligerThurston.FiniteSlot.Full
