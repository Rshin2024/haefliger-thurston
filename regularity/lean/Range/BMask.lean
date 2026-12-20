import Range.BPartition
import Range.BRefine

/-! A refinement transports sets of indices to the target pieces they cover. -/
noncomputable section
namespace HTRange
open FiniteTransport

variable {n : ℕ} {U V W : Set (E n)} {ι κ τ : Type}
    {P : Partition U ι} {Q : Partition V κ} {R : Partition W τ}
    {f g u : E n → E n}

theorem Partition.Realized.region_injective (hp : P.Realized) :
    Function.Injective P.region := by
  intro s t h
  ext i
  obtain ⟨x, hx⟩ := hp i
  rw [← P.mem_region_iff hx, ← P.mem_region_iff hx, h]

namespace Refines

variable (h : Refines P Q f)

theorem imageMask_iUnion (s : Set ι) :
    h.imageMask s = ⋃ i ∈ s, h.imageMask {i} := by
  ext j
  simp only [imageMask, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff, exists_eq_left]
  constructor <;> rintro ⟨i,hi,e⟩ <;> exact ⟨i,hi,e⟩

theorem region_imageMask (s : Set ι) :
    Q.region (h.imageMask s) = f '' (P.region s) := by
  ext y
  rw [Q.mem_region]
  constructor
  · rintro ⟨j,⟨i,hi,e⟩,hy⟩
    obtain ⟨x,hx,rfl⟩ := h.stable i j e hy
    exact ⟨x,(P.mem_region_iff hx s).mpr hi,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨j,hj⟩ := Q.cover _ (h.into (P.region_sub s hx))
    obtain ⟨i,hi,hx'⟩ := (P.mem_region s).mp hx
    exact ⟨j,⟨i,hi,_,hj,x,hx',rfl⟩,hj⟩

theorem mem_imageMask_iff {j : κ} {x : E n} (hx : x ∈ Q.part j) (s : Set ι) :
    j ∈ h.imageMask s ↔ x ∈ f '' (P.region s) := by
  rw [← h.region_imageMask, Q.mem_region_iff hx]

theorem occupied {s : Set ι} {j : κ} (hj : j ∈ h.imageMask s) : (Q.part j).Nonempty := by
  obtain ⟨_,_,x,hx,_⟩ := hj
  exact ⟨x,hx⟩

theorem imageMask_comp (h' : Refines Q R g) (hc : Refines P R u)
    (he : Set.EqOn u (g ∘ f) U) (s : Set ι) :
    hc.imageMask s = h'.imageMask (h.imageMask s) := by
  ext j
  by_cases hj : (R.part j).Nonempty
  · obtain ⟨x,hx⟩ := hj
    rw [hc.mem_imageMask_iff hx, h'.mem_imageMask_iff hx, h.region_imageMask,
      Set.image_image, Set.image_congr (he.mono (P.region_sub s))]
    rfl
  exact iff_of_false (fun e => hj (hc.occupied e)) (fun e => hj (h'.occupied e))

end Refines
end HTRange
