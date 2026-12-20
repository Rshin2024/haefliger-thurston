import Range.BBinary
import Range.BBallLike

/-! Reduced homology of finite disjoint unions of open ball images. -/
noncomputable section
namespace HTRange
open FiniteOrderTools FiniteOrderTools.Placement.Linear
open FiniteTransport

section Binary

variable {M N L : Model}

private def intoFirst (b : Binary M N L) : Model.Map M L where
  f x := b.mix.pair x (N.base _)
  based _ := b.mix.based _
  pull x v := by rw [b.mix.natural, N.base_pull]

private def intoSecond (b : Binary M N L) : Model.Map N L where
  f y := b.mix.pair (M.base _) y
  based _ := b.mix.based _
  pull y v := by rw [b.mix.natural, M.base_pull]

private theorem zero_through {j : ℕ} (f : Model.Map L M) (g : Model.Map M L)
    (h : Fill M j) (z : L.complex.H j) : (g.comp f).chain.map j z = 0 := by
  have e : (g.comp f).chain.map j z = g.chain.map j (f.chain.map j z) := by
    obtain ⟨x, rfl⟩ := L.complex.cls_surj j z
    rw [Assembly.ChainMap.map_cls, Assembly.ChainMap.map_cls, Assembly.ChainMap.map_cls]
    exact congrArg (L.complex.cls j) (Subtype.ext (f.comp_linear g x.val))
  rw [e, h.elim (f.chain.map j z) 0, map_zero]

/-- Each side of the binary homology formula factors through a vanishing group. -/
theorem binary_fill {p : ℕ} (b : Binary M N L)
    (hm : ∀ j : ℕ, j < p → Fill M j) (hn : ∀ j : ℕ, j < p → Fill N j)
    (j : ℕ) (hj : j < p) : Fill L j := by
  cases j with
  | zero => exact fill_zero _
  | succ j =>
    have low : Assembly.Basis.AcyclicBelow M.complex (j+1) :=
      fun k _ hk => hm k (hk.trans hj)
    have kill (z : L.complex.H (j+1)) : z = 0 := by
      have h₁ : b.left.chain.map (j+1) z = 0 :=
        zero_through b.first (intoFirst b) (hm _ hj) z
      have h₂ : b.right.chain.map (j+1) z = 0 :=
        zero_through b.second (intoSecond b) (hn _ hj) z
      rw [← b.split low z, h₁, h₂, add_zero]
    exact ⟨fun x y => (kill x).trans (kill y).symm⟩

private theorem point_fill (M : Model) (one : ∀ k, Subsingleton (M.obj k)) (j : ℕ) :
    Fill M j := by
  have trivial : M.grade j = ⊥ := by
    apply le_bot_iff.mp
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨x, rfl⟩
    exact AddSubgroup.mem_bot.mpr (by rw [(one j).elim x (M.base j), Model.red_base])
  apply (M.complex.vanishes j).mpr
  intro z hz
  have h : z ∈ M.grade j := hz.1
  rw [trivial, AddSubgroup.mem_bot] at h
  subst z
  exact AddSubgroup.zero_mem _

end Binary

section Union
variable {n r p : ℕ}

private theorem x_empty {k : ℕ} (x : XObj n r ∅ k) : x = xBase n r ∅ k := by
  obtain ⟨_, _, sub, supp⟩ := x.property
  apply XObj.ext
  intro t
  apply Equiv.ext
  intro a
  exact supp t a fun ha => sub ha

private theorem z_empty (M : Marks) (k : ℕ) (z : ZObj n r M ∅ k) :
    z = zBase n r M ∅ k := by
  induction z using Quotient.inductionOn with
  | _ y =>
    have h : y = yBase n r M ∅ k :=
      YObj.ext (x_empty y.base) fun i l => x_empty (y.entry i l)
    exact congrArg YObj.cls h

private theorem split_open_union {U V : Set (E n)}
    (hu : IsOpen U) (hv : IsOpen V) (hd : Disjoint U V) : Split (U ∪ V) U := by
  refine ⟨Set.subset_union_left, ?_, hu.preimage continuous_subtype_val⟩
  rw [← isOpen_compl_iff]
  have e : (Subtype.val ⁻¹' U : Set (U ∪ V : Set (E n)))ᶜ = Subtype.val ⁻¹' V := by
    ext x
    exact ⟨fun h => x.property.resolve_left h, fun h h' => Set.disjoint_left.mp hd h' h⟩
  rw [e]
  exact hv.preimage continuous_subtype_val

private theorem union_fill (C : Set (E n) → Model)
    (empty : ∀ j : ℕ, Fill (C ∅) j)
    (one : ∀ {V}, BallLike r V → ∀ j : ℕ, j < p → Fill (C V) j)
    (split : ∀ {A V}, Split A V → Binary (C V) (C (A \ V)) (C A))
    {U : Set (E n)} (hU : BallUnion r U) (j : ℕ) (hj : j < p) : Fill (C U) j := by
  classical
  obtain ⟨ι, fin, V, hv, disj, rfl⟩ := hU
  have aux (s : Finset ι) : ∀ l : ℕ, l < p → Fill (C (⋃ i ∈ s, V i)) l := by
    induction s using Finset.induction_on with
    | empty =>
      intro l _
      simpa using empty l
    | @insert i s hi ih =>
      let W := ⋃ a ∈ s, V a
      have ho : IsOpen W := isOpen_biUnion fun a _ => (hv a).1
      have hd : Disjoint (V i) W := by
        apply Set.disjoint_left.mpr
        intro x hx hy
        obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp hy
        exact Set.disjoint_left.mp (disj (show i ≠ a by rintro rfl; exact hi ha)) hx hxa
      have diff : (V i ∪ W) \ V i = W := by
        ext x
        exact ⟨fun h => h.1.resolve_left h.2,
          fun h => ⟨Or.inr h, fun h' => Set.disjoint_left.mp hd h' h⟩⟩
      have b := split (split_open_union (hv i).1 ho hd)
      rw [diff] at b
      rw [Finset.set_biUnion_insert]
      exact binary_fill b (one (hv i)) ih
  simpa using aux Finset.univ j hj

/-- The exterior quotient over the empty support has one simplex per degree. -/
theorem z_empty_fill (n r : ℕ) (M : Marks) (j : ℕ) : Fill (Z n r M ∅) j :=
  point_fill _ (fun k => ⟨fun x y => (z_empty M k x).trans (z_empty M k y).symm⟩) j

/-- The induction over components uses only ball vanishing and clopen binary assembly. -/
theorem ballUnion_fill_of (M : Marks)
    (one : ∀ {V : Set (E n)}, BallLike r V → ∀ j : ℕ, j < p → Fill (Z n r M V) j)
    {U : Set (E n)} (hU : BallUnion r U) (j : ℕ) (hj : j < p) : Fill (Z n r M U) j :=
  union_fill (Z n r M) (z_empty_fill n r M) one (zBinary n r M) hU j hj

/-- Lower vanishing on the whole space passes to each finite disjoint union
of open sets diffeomorphic to balls, including the empty union. -/
theorem ballUnion_fill (hr : 1 ≤ r)
    (h : ∀ M : Marks, ∀ j : ℕ, j < p → Fill (Z n r M Set.univ) j)
    (M : Marks) {U : Set (E n)} (hU : BallUnion r U) (j : ℕ) (hj : j < p) :
    Fill (Z n r M U) j :=
  ballUnion_fill_of M (fun hV => ballLike_fill hr h M hV) hU j hj

/-- The form required by the binary homotopies on the mixed complex. -/
theorem ballUnion_acyclic (hr : 1 ≤ r)
    (h : ∀ M : Marks, ∀ j : ℕ, j < p → Fill (Z n r M Set.univ) j)
    (M : Marks) {U : Set (E n)} (hU : BallUnion r U) :
    Assembly.Basis.AcyclicBelow (Z n r M U).complex p :=
  fun j _ hj => ballUnion_fill hr h M hU j hj

end Union
end HTRange
