import Range.MY
import Mathlib.Tactic.Group

/-! Independent vertex clocks for the base and the marked blocks. -/
noncomputable section
namespace HTRange.YObj
open FiniteTransport Critical.Component Critical.Shift Equiv

variable {n r k j m : ℕ} {M : Marks} {U : Set (E n)}

/-- Before normalization, evaluate the base and the relative motion
at their respective clocks. -/
private def rawClock (x : YObj n r M U k) (a b : Fin (j+1) → Fin (k+1))
    (i : M.B) (l : Fin (M.len i)) (s : Δ j) : Perm (E n) :=
  x.base.val.val (stdSimplex.map a s) * x.w i l (stdSimplex.map b s)

private theorem rawClock_regular (x : YObj n r M U k) (a b : Fin (j+1) → Fin (k+1))
    (i : M.B) (l : Fin (M.len i)) : Family r (rawClock x a b i l) :=
  (x.base.val.regular.precomp (stdSimplex.continuous_map a)).mul
    ((x.base.val.regular.inv.mul (x.entry i l).val.regular).precomp
      (stdSimplex.continuous_map b))

private def clockEntry (x : YObj n r M U k) (a b : Fin (j+1) → Fin (k+1))
    (i : M.B) (l : Fin (M.len i)) : XObj n r U j := by
  refine ⟨Plot.normalize _ (rawClock_regular x a b i l), ?_⟩
  obtain ⟨K, hK, hKU, hg⟩ := x.base.property
  obtain ⟨L, hL, hLU, hu⟩ := (x.entry i l).property
  have hs (s : Δ j) : Supported (K ∪ L) (rawClock x a b i l s) :=
    ((hg (stdSimplex.map a s)).mono Set.subset_union_left).mul
      (((hg (stdSimplex.map b s)).inv.mono Set.subset_union_left).mul
        ((hu (stdSimplex.map b s)).mono Set.subset_union_right))
  exact ⟨K ∪ L, hK.union hL, Set.union_subset hKU hLU,
    fun s => (hs s).mul (hs (origin j)).inv⟩

private theorem clock_w (x : YObj n r M U k) (a b : Fin (j+1) → Fin (k+1))
    (i : M.B) (l : Fin (M.len i)) (s : Δ j) :
    ((x.base.val.pull a).val s)⁻¹ * (clockEntry x a b i l).val.val s =
      x.base.val.val (stdSimplex.map a (origin j)) *
      (x.w i l (stdSimplex.map b s) * (x.w i l (stdSimplex.map b (origin j)))⁻¹) *
      (x.base.val.val (stdSimplex.map a (origin j)))⁻¹ := by
  simp only [Plot.pull, Plot.normalize, clockEntry, rawClock, Function.comp_apply]
  group

private theorem moved_clock (x : YObj n r M U k) (a b : Fin (j+1) → Fin (k+1))
    (i : M.B) (g : XObj n r U j) (hg : g.val = x.base.val.pull a)
    {v : E n} (hv : v ∈ moved g (clockEntry x a b i)) :
    (x.base.val.val (stdSimplex.map a (origin j)))⁻¹ v ∈ x.active i := by
  obtain ⟨l, s, hs⟩ := hv
  let G := x.base.val.val (stdSimplex.map a (origin j))
  by_contra h
  have fix (t : Δ k) : x.w i l t (G⁻¹ v) = G⁻¹ v := by
    by_contra ne
    exact h ((x.mem_active i _).mpr ⟨l, t, ne⟩)
  have back (t : Δ k) : (x.w i l t)⁻¹ (G⁻¹ v) = G⁻¹ v :=
    ((x.w i l t).symm_apply_eq).mpr (fix t).symm
  have he : ((g.val.val s)⁻¹ * (clockEntry x a b i l).val.val s) v = v := by
    rw [hg, clock_w]
    change (G * (x.w i l _ * (x.w i l _)⁻¹) * G⁻¹) v = v
    simp only [Perm.mul_apply, back, fix]
    exact G.apply_symm_apply v
  exact hs (((g.val.val s).symm_apply_eq).mp he)

/-- Use one clock for the base and an independent clock for each entire block. -/
def retime (x : YObj n r M U k) (a : Fin (j+1) → Fin (k+1))
    (b : M.B → Fin (j+1) → Fin (k+1)) : YObj n r M U j where
  base := x.base.pull a
  entry i := clockEntry x a (b i) i
  disjoint := by
    intro i i' hi
    apply Set.disjoint_left.mpr
    intro v hv hv'
    exact Set.disjoint_left.mp (x.disjoint hi)
      (moved_clock x a (b i) i (x.base.pull a) rfl hv)
      (moved_clock x a (b i') i' (x.base.pull a) rfl hv')

theorem retime_base_val (x : YObj n r M U k) (a : Fin (j+1) → Fin (k+1))
    (b : M.B → Fin (j+1) → Fin (k+1)) (s : Δ j) :
    (x.retime a b).base.val.val s =
      x.base.val.val (stdSimplex.map a s) * (x.base.val.val (stdSimplex.map a (origin j)))⁻¹ :=
  rfl

theorem retime_entry_val (x : YObj n r M U k) (a : Fin (j+1) → Fin (k+1))
    (b : M.B → Fin (j+1) → Fin (k+1)) (i : M.B) (l : Fin (M.len i)) (s : Δ j) :
    ((x.retime a b).entry i l).val.val s =
      x.base.val.val (stdSimplex.map a s) * x.w i l (stdSimplex.map (b i) s) *
        (x.base.val.val (stdSimplex.map a (origin j)) *
          x.w i l (stdSimplex.map (b i) (origin j)))⁻¹ := rfl

theorem retime_w (x : YObj n r M U k) (a : Fin (j+1) → Fin (k+1))
    (b : M.B → Fin (j+1) → Fin (k+1)) (i : M.B) (l : Fin (M.len i)) (s : Δ j) :
    (x.retime a b).w i l s =
      x.base.val.val (stdSimplex.map a (origin j)) *
        (x.w i l (stdSimplex.map (b i) s) * (x.w i l (stdSimplex.map (b i) (origin j)))⁻¹) *
        (x.base.val.val (stdSimplex.map a (origin j)))⁻¹ :=
  clock_w x a (b i) i l s

theorem active_retime (x : YObj n r M U k) (a : Fin (j+1) → Fin (k+1))
    (b : M.B → Fin (j+1) → Fin (k+1)) (i : M.B) :
    (x.retime a b).active i ⊆ x.base.val.val (stdSimplex.map a (origin j)) '' x.active i :=
  fun v hv => ⟨_, moved_clock x a (b i) i (x.base.pull a) rfl hv,
    (x.base.val.val (stdSimplex.map a (origin j))).apply_symm_apply v⟩

theorem retime_diag (x : YObj n r M U k) (u : Fin (j+1) → Fin (k+1)) :
    x.retime u (fun _ => u) = x.pull u := by
  refine YObj.ext ?_ ?_
  · rfl
  intro i l
  apply XObj.ext
  intro s
  rw [retime_entry_val]
  simp only [w, mul_inv_cancel_left]
  rfl

theorem retime_comp (x : YObj n r M U k) (a : Fin (j+1) → Fin (k+1))
    (b : M.B → Fin (j+1) → Fin (k+1)) (a' : Fin (m+1) → Fin (j+1))
    (b' : M.B → Fin (m+1) → Fin (j+1)) :
    (x.retime a b).retime a' b' = x.retime (a ∘ a') (fun i => b i ∘ b' i) := by
  apply YObj.ext (x.base.pull_comp a a')
  intro i l
  apply XObj.ext
  intro s
  rw [retime_entry_val, retime_entry_val]
  simp only [retime_base_val, retime_w, stdSimplex.map_comp_apply]
  group

theorem retime_base (a : Fin (j+1) → Fin (k+1)) (b : M.B → Fin (j+1) → Fin (k+1)) :
    (yBase n r M U k).retime a b = yBase n r M U j := by
  apply YObj.ext (XObj.pull_base a)
  intro i l
  apply XObj.ext
  intro s
  rw [retime_entry_val]
  simp only [yBase, xBase, w, inv_one, one_mul]

theorem retime_constant (x : YObj n r M U k) (a : Fin (j+1) → Fin (k+1))
    (b : M.B → Fin (j+1) → Fin (k+1)) (i : M.B) (h : ∀ t, b i t = b i 0) :
    (x.retime a b).active i = ∅ := by
  have collapse (s : Δ j) :
      stdSimplex.map (b i) s = stdSimplex.map (b i) (origin j) := by
    let f : Fin (j+1) → Fin 1 := fun _ => 0
    let g : Fin 1 → Fin (k+1) := fun _ => b i 0
    have he : b i = g ∘ f := funext h
    rw [he, ← stdSimplex.map_comp_apply, ← stdSimplex.map_comp_apply]
    exact congrArg (stdSimplex.map g) (Subsingleton.elim _ _)
  apply Set.eq_empty_of_forall_notMem
  intro v hv
  obtain ⟨l,s,hs⟩ := ((x.retime a b).mem_active i v).mp hv
  apply hs
  rw [retime_w, collapse s, mul_inv_cancel, mul_one, mul_inv_cancel, Perm.one_apply]

end HTRange.YObj
