import Range.BKeep
import Range.BPartition
import Range.RCuts

/-! The erasures attached to a finite partition of a carrier. -/
noncomputable section
namespace HTRange.Partition
open FiniteOrderTools.Placement.Linear FiniteTransport

variable {n : ℕ} {U : Set (E n)} {ι : Type}

def keep [Finite ι] (P : Partition U ι) (r : ℕ) (M : Marks) (s : Set ι) :
    Model.Map (Z n r M U) (Z n r M U) :=
  zKeep n r M (P.region_split s)

variable [Finite ι]

theorem keep_region (P : Partition U ι) (r : ℕ) (M : Marks)
    {W : Set (E n)} (s : Set ι) (h : Split U W) (e : P.region s = W) :
    P.keep r M s = zKeep n r M h := by
  subst W
  rfl

theorem keep_singleton (P : Partition U ι) (r : ℕ) (M : Marks) (i : ι) :
    P.keep r M {i} = zKeep n r M (P.split i) :=
  P.keep_region r M _ _ (P.region_singleton i)

theorem keep_singleton_compl (P : Partition U ι) (r : ℕ) (M : Marks) (i : ι) :
    P.keep r M ({i} : Set ι)ᶜ = zKeep n r M (P.split i).compl :=
  P.keep_region r M _ _ (by rw [P.region_compl, P.region_singleton])

theorem keep_all (P : Partition U ι) {r k : ℕ} {M : Marks}
    (x : (Z n r M U).obj k) : (P.keep r M Set.univ).f x = x :=
  zKeep_all (P.region_split _) P.region_univ x

theorem keep_empty (P : Partition U ι) {r k : ℕ} {M : Marks}
    (x : (Z n r M U).obj k) : (P.keep r M ∅).f x = (Z n r M U).base k :=
  zKeep_empty (P.region_split _) P.region_empty x

theorem keep_inter (P : Partition U ι) {r k : ℕ} {M : Marks} (s t : Set ι)
    (x : (Z n r M U).obj k) :
    (P.keep r M s).f ((P.keep r M t).f x) = (P.keep r M (s ∩ t)).f x :=
  zKeep_inter (P.region_split s) (P.region_split t)
    (P.region_split _) (P.region_inter s t) x

def cuts (P : Partition U ι) (r : ℕ) (M : Marks) : R.Cuts (Z n r M U) ι where
  keep := P.keep r M
  all := by
    intro k x _
    exact zKeep_all_linear (P.region_split _) P.region_univ x
  empty := by
    intro k x hx
    exact zKeep_empty_linear (P.region_split _) P.region_empty hx
  inter := by
    intro s t k x _
    exact zKeep_inter_linear (P.region_split s) (P.region_split t)
      (P.region_split _) (P.region_inter s t) x

theorem cuts_keep (P : Partition U ι) (r : ℕ) (M : Marks) (s : Set ι) :
    (P.cuts r M).keep s = zKeep n r M (P.region_split s) := rfl

end HTRange.Partition
