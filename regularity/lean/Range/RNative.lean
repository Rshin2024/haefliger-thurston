import Range.PFlagLaws
import FiniteDirect.AffinePlotSimplex
import Mathlib.Data.Finset.Sort

/-! Canonical subflags detected by the nonzero coordinates of parameter words. -/
noncomputable section
namespace HTRange.R
open FiniteOrderTools.AffinePlot
open scoped Classical

variable {p B h k m l : ℕ}

def Supported (α : Flag p B h) (v : Fin (k+1) → Point (p+1)) : Prop :=
  ∀ i d, (v i).val d ≠ 0 → ∃ j, α.dim j = d

structure Cell (p B k : ℕ) where
  h : ℕ
  γ : Flag p B h
  v : Fin (k+1) → Point (p+1)
  mask : ∀ d, (∃ i, (v i).val d ≠ 0) ↔ ∃ j, γ.dim j = d

abbrev Cell.first (c : Cell p B k) := c.γ.first

theorem Cell.dim_injective (c : Cell p B k) : Function.Injective c.γ.dim :=
  c.γ.dim_injective

theorem Cell.supported (c : Cell p B k) : Supported c.γ c.v :=
  fun i d hd => (c.mask d).mp ⟨i, hd⟩

theorem Supported.sub {α : Flag p B h} {v : Fin (k+1) → Point (p+1)}
    (hv : Supported α v) (e : Fin (m+1) ↪o Fin (k+1)) :
    Supported α (v ∘ e) := fun i => hv (e i)

theorem Supported.lift {α : Flag p B h} {v : Fin (k+1) → Point (p+1)}
    (e : Fin (m+1) ↪o Fin (h+1)) (hv : Supported (α.restrict e) v) :
    Supported α v := by
  intro i d hd
  obtain ⟨j, hj⟩ := hv i d hd
  exact ⟨e j, hj⟩

private def selected (α : Flag p B h) (v : Fin (k+1) → Point (p+1)) :=
  Finset.univ.filter (fun j => ∃ i, (v i).val (α.dim j) ≠ 0)

private theorem mem_selected (α : Flag p B h) (v : Fin (k+1) → Point (p+1)) (j : Fin (h+1)) :
    j ∈ selected α v ↔ ∃ i, (v i).val (α.dim j) ≠ 0 := by simp [selected]

private theorem selected_nonempty (α : Flag p B h) (v : Fin (k+1) → Point (p+1))
    (hv : Supported α v) : (selected α v).Nonempty := by
  have hne : ∃ d, (v 0).val d ≠ 0 := by
    by_contra! he
    have hw := weights (v 0)
    simp [he] at hw
  obtain ⟨d, hd⟩ := hne
  obtain ⟨j, rfl⟩ := hv 0 d hd
  exact ⟨j, (mem_selected α v j).mpr ⟨0, hd⟩⟩

def nativeHeight (α : Flag p B h) (v : Fin (k+1) → Point (p+1)) :=
  (selected α v).card - 1

private theorem selected_card (α : Flag p B h) (v : Fin (k+1) → Point (p+1))
    (hv : Supported α v) : (selected α v).card = nativeHeight α v + 1 :=
  (Nat.sub_add_cancel (Finset.card_pos.mpr (selected_nonempty α v hv))).symm

def nativePick (α : Flag p B h) (v : Fin (k+1) → Point (p+1)) (hv : Supported α v) :
    Fin (nativeHeight α v + 1) ↪o Fin (h+1) :=
  (selected α v).orderEmbOfFin (selected_card α v hv)

def native (α : Flag p B h) (v : Fin (k+1) → Point (p+1)) (hv : Supported α v) :
    Cell p B k where
  h := nativeHeight α v
  γ := α.restrict (nativePick α v hv)
  v := v
  mask d := by
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨j, rfl⟩ := hv i d hi
      have hj : j ∈ Set.range (nativePick α v hv) := by
        rw [nativePick, Finset.range_orderEmbOfFin]
        exact (mem_selected α v j).mpr ⟨i, hi⟩
      obtain ⟨q, rfl⟩ := hj
      exact ⟨q, rfl⟩
    · rintro ⟨j, rfl⟩
      exact (mem_selected α v _).mp (Finset.orderEmbOfFin_mem _ (selected_card α v hv) j)

def nativeArrow (α : Flag p B h) (v : Fin (k+1) → Point (p+1)) (hv : Supported α v) :
    Arrow α.first (native α v hv).first := α.initial (nativePick α v hv)

@[simp] theorem native_v (α : Flag p B h) (v : Fin (k+1) → Point (p+1)) (hv : Supported α v) :
    (native α v hv).v = v := rfl

theorem native_h_le (α : Flag p B h) (v : Fin (k+1) → Point (p+1)) (hv : Supported α v) :
    (native α v hv).h ≤ h := by
  change nativeHeight α v ≤ h
  simpa using Fintype.card_le_of_injective _ (nativePick α v hv).injective

namespace Cell

def sub (c : Cell p B k) (e : Fin (m+1) ↪o Fin (k+1)) : Cell p B m :=
  native c.γ (c.v ∘ e) (c.supported.sub e)

def pick (c : Cell p B k) (e : Fin (m+1) ↪o Fin (k+1)) :
    Fin ((c.sub e).h+1) ↪o Fin (c.h+1) := nativePick c.γ (c.v ∘ e) (c.supported.sub e)

def arrow (c : Cell p B k) (e : Fin (m+1) ↪o Fin (k+1)) :
    Arrow c.first (c.sub e).first := c.γ.initial (c.pick e)

def face (c : Cell p B (k+1)) (j : Fin (k+2)) : Cell p B k :=
  c.sub j.succAboveOrderEmb

def faceArrow (c : Cell p B (k+1)) (j : Fin (k+2)) :
    Arrow c.first (c.face j).first := c.arrow j.succAboveOrderEmb

@[simp] theorem sub_v (c : Cell p B k) (e : Fin (m+1) ↪o Fin (k+1)) :
    (c.sub e).v = c.v ∘ e := rfl

theorem sub_h_le (c : Cell p B k) (e : Fin (m+1) ↪o Fin (k+1)) :
    (c.sub e).h ≤ c.h := native_h_le _ _ _

theorem restrict_pick (c : Cell p B k) (e : Fin (m+1) ↪o Fin (k+1)) :
    c.γ.restrict (c.pick e) = (c.sub e).γ := rfl

theorem dim_pick (c : Cell p B k) (e : Fin (m+1) ↪o Fin (k+1))
    (j : Fin ((c.sub e).h+1)) : c.γ.dim (c.pick e j) = (c.sub e).γ.dim j := rfl

end Cell

/-- The nonzero coordinates determine the ordered selection, including its first arrow. -/
theorem native_unique (α : Flag p B h) (v : Fin (k+1) → Point (p+1))
    (hv : Supported α v) (e : Fin (l+1) ↪o Fin (h+1))
    (hm : ∀ d, (∃ i, (v i).val d ≠ 0) ↔ ∃ j, (α.restrict e).dim j = d) :
    native α v hv = ⟨l, α.restrict e, v, hm⟩ ∧
    HEq (nativeArrow α v hv) (α.initial e) := by
  have hs : selected α v = Finset.univ.map e.toEmbedding := by
    ext i
    rw [mem_selected, hm, Finset.mem_map]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨j, Finset.mem_univ _, α.dim_injective hj⟩
    · rintro ⟨j, _, rfl⟩
      exact ⟨j, rfl⟩
  have hh : nativeHeight α v = l := by
    rw [nativeHeight, hs, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    omega
  subst l
  have he : e = nativePick α v hv := by
    apply Finset.orderEmbOfFin_unique' (selected_card α v hv)
    intro i
    rw [hs]
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  subst e
  exact ⟨rfl, HEq.rfl⟩

theorem native_restrict (α : Flag p B h) (e : Fin (m+1) ↪o Fin (h+1))
    (v : Fin (k+1) → Point (p+1)) (hv : Supported (α.restrict e) v) :
    native (α.restrict e) v hv = native α v (hv.lift e) :=
  (native_unique α v (hv.lift e) ((nativePick _ _ hv).trans e)
    (native (α.restrict e) v hv).mask).1.symm

theorem nativeArrow_restrict (α : Flag p B h) (e : Fin (m+1) ↪o Fin (h+1))
    (v : Fin (k+1) → Point (p+1)) (hv : Supported (α.restrict e) v) :
    HEq ((α.initial e).trans (nativeArrow (α.restrict e) v hv))
      (nativeArrow α v (hv.lift e)) := by
  exact (heq_of_eq (α.initial_trans e (nativePick _ _ hv))).trans
    (native_unique α v (hv.lift e) ((nativePick _ _ hv).trans e)
      (native (α.restrict e) v hv).mask).2.symm

theorem native_sub (α : Flag p B h) (v : Fin (k+1) → Point (p+1))
    (hv : Supported α v) (e : Fin (m+1) ↪o Fin (k+1)) :
    (native α v hv).sub e = native α (v ∘ e) (hv.sub e) :=
  native_restrict α (nativePick α v hv) (v ∘ e) ((native α v hv).supported.sub e)

theorem nativeArrow_sub (α : Flag p B h) (v : Fin (k+1) → Point (p+1))
    (hv : Supported α v) (e : Fin (m+1) ↪o Fin (k+1)) :
    HEq ((nativeArrow α v hv).trans ((native α v hv).arrow e))
      (nativeArrow α (v ∘ e) (hv.sub e)) :=
  nativeArrow_restrict α (nativePick α v hv) (v ∘ e) ((native α v hv).supported.sub e)

theorem zero_mask (α : Flag p B 0) (v : Fin (k+1) → Point (p+1)) (hv : Supported α v) :
    ∀ d, (∃ i, (v i).val d ≠ 0) ↔ ∃ j, α.dim j = d := by
  intro d
  constructor
  · rintro ⟨i, hi⟩
    exact hv i d hi
  · rintro ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := selected_nonempty α v hv
    rw [show j = i by omega]
    exact (mem_selected α v i).mp hi

theorem native_zero (α : Flag p B 0) (v : Fin (k+1) → Point (p+1)) (hv : Supported α v) :
    native α v hv = ⟨0, α, v, zero_mask α v hv⟩ :=
  (native_unique α v hv (OrderEmbedding.id (Fin (0+1))) (zero_mask α v hv)).1

theorem nativeArrow_zero (α : Flag p B 0) (v : Fin (k+1) → Point (p+1)) (hv : Supported α v) :
    HEq (nativeArrow α v hv) (Arrow.id α.first) :=
  (native_unique α v hv (OrderEmbedding.id (Fin (0+1))) (zero_mask α v hv)).2.trans (heq_of_eq (α.refl 0))

namespace Cell

theorem sub_id (c : Cell p B k) : c.sub (OrderEmbedding.id (Fin (k+1))) = c :=
  (native_unique c.γ c.v c.supported (OrderEmbedding.id (Fin (c.h+1))) c.mask).1

theorem arrow_id (c : Cell p B k) : HEq (c.arrow (OrderEmbedding.id (Fin (k+1)))) (Arrow.id c.first) :=
  (native_unique c.γ c.v c.supported (OrderEmbedding.id (Fin (c.h+1))) c.mask).2.trans (heq_of_eq (c.γ.refl 0))

theorem sub_trans (c : Cell p B k) (e : Fin (m+1) ↪o Fin (k+1)) (f : Fin (l+1) ↪o Fin (m+1)) :
    (c.sub e).sub f = c.sub (f.trans e) :=
  native_sub c.γ (c.v ∘ e) (c.supported.sub e) f

theorem arrow_trans (c : Cell p B k) (e : Fin (m+1) ↪o Fin (k+1)) (f : Fin (l+1) ↪o Fin (m+1)) :
    HEq ((c.arrow e).trans ((c.sub e).arrow f)) (c.arrow (f.trans e)) :=
  nativeArrow_sub c.γ (c.v ∘ e) (c.supported.sub e) f

end Cell
end HTRange.R
