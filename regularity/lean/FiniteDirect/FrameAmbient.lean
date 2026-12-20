import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Finite partitions on an embedded compactum with smooth ambient formulas. -/
noncomputable section
namespace FiniteOrderTools.FiniteGerms.Front
open scoped Topology ContDiff
open Set Function

variable {X V : Type} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

lemma ambient_average (r : X → V) (cr : Continuous r) (ir : Injective r)
    (U : X → Set X) (ho : ∀ x, IsOpen (U x)) (hs : ∀ x, x ∈ U x) :
    ∃ (s : Finset X) (f : X → V → ℝ),
      (∀ x, ContDiff ℝ ∞ (f x)) ∧ (∀ x u, 0 ≤ f x u) ∧
      (∀ y, ∑ x ∈ s, f x (r y) = 1) ∧
      (∀ x y, y ∉ U x → f x (r y) = 0) := by
  classical
  obtain ⟨s,hcov⟩ := isCompact_univ.elim_finite_subcover U ho
    (show univ ⊆ ⋃ x, U x from fun x _ => mem_iUnion.mpr ⟨x,hs x⟩)
  have op (x : X) : IsOpen ((r '' (U x)ᶜ)ᶜ) :=
    ((ho x).isClosed_compl.isCompact.image cr).isClosed.isOpen_compl
  choose g supp sm range using fun x => (op x).exists_contDiff_support_eq (n:=⊤)
  obtain ⟨p,hp,sp,rp⟩ := (isCompact_range cr).isClosed.isOpen_compl.exists_contDiff_support_eq (n:=⊤)
  let den (u : V) := ∑ x ∈ s, g x u
  have sd : ContDiff ℝ ∞ den := ContDiff.sum (fun x _ => sm x)
  have nonneg (x : X) (u : V) : 0 ≤ g x u := (range x (mem_range_self _)).1
  have np (u : V) : 0 ≤ p u := (rp (mem_range_self _)).1
  have pin (y : X) : p (r y) = 0 := by
    by_contra h
    have e : r y ∈ support p := h
    rw [hp] at e
    exact e (mem_range_self _)
  have dp (y : X) : 0 < den (r y) := by
    obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp (hcov (mem_univ y))
    have hh : r y ∈ support (g x) := by
      rw [supp]
      rintro ⟨z,hz,eq⟩
      exact hz ((ir eq).symm ▸ hy)
    exact Finset.sum_pos' (fun i _ => nonneg i _) ⟨x,hx,lt_of_le_of_ne (nonneg _ _) (Ne.symm hh)⟩
  have pos (u : V) : 0 < den u + p u := by
    by_cases h : u ∈ Set.range r
    · obtain ⟨y,rfl⟩ := h
      exact add_pos_of_pos_of_nonneg (dp y) (np _)
    · have e : u ∈ support p := by rw [hp]; exact h
      exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => nonneg i _)
        (lt_of_le_of_ne (np _) (Ne.symm e))
  refine ⟨s,fun x u => g x u / (den u + p u),
    fun x => (sm x).div (sd.add sp) (fun u => (pos u).ne'),
    fun x u => div_nonneg (nonneg x u) (pos _).le,?_,?_⟩
  · intro y
    rw [←Finset.sum_div,pin,add_zero]
    exact div_self (dp y).ne'
  · intro x y h
    have e : g x (r y) = 0 := by
      by_contra he
      have hm : r y ∈ support (g x) := he
      rw [supp] at hm
      exact hm ⟨y,h,rfl⟩
    change g x (r y) / _ = 0
    rw [e,zero_div]

end FiniteOrderTools.FiniteGerms.Front
