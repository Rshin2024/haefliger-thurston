import Range.BGPass
import Range.BGMask
import Range.BCuts

/-! # Face-to-parent transfer on actual open carriers

The child may contain unused pieces meeting the parent. Restrict the child
to the image mask before including its support. These identities hold on
the full based model maps and thus on arbitrary chains.
-/
noncomputable section
namespace HTRange.Partition
open FiniteOrderTools.Placement.Linear FiniteTransport

variable {n : ℕ} {U V W D : Set (E n)} {ι κ τ : Type}
    (r : ℕ) (M : Marks) (P : Partition U ι) (Q : Partition V κ) (R : Partition W τ)
    (m : Set ι → Set κ) (l : Set κ → Set τ)
    (hm : ∀ s, Q.region (m s) = Q.region (m Set.univ) ∩ P.region s)
    (hl : ∀ t, R.region (l t) = R.region (l Set.univ) ∩ Q.region t)

theorem transfer_sub (h : ∀ s, Q.region (m s) = Q.region (m Set.univ) ∩ P.region s) :
    Q.region (m Set.univ) ⊆ U := by
  intro x hx
  rw [h Set.univ] at hx
  exact P.region_sub _ hx.2

/-- Transfer from the finer child partition to the parent, dropping unused pieces. -/
def transfer : Model.Map (Z n r M V) (Z n r M U) :=
  zPass n r M (Q.region_split (m Set.univ)) (transfer_sub P Q m hm)

/-- Strict composition for any direct mask agreeing on the set of retained atoms. -/
theorem transfer_comp_of (t : Set ι → Set τ)
    (ht : ∀ s, R.region (t s) = R.region (t Set.univ) ∩ P.region s)
    (h : t Set.univ = l (m Set.univ)) :
    (transfer r M P Q m hm).comp (transfer r M Q R l hl) = transfer r M P R t ht := by
  exact zPass_comp n r M (R.region_split _) (transfer_sub Q R l hl)
    (Q.region_split _) (transfer_sub P Q m hm) (R.region_split _) (transfer_sub P R t ht)
    ((congrArg R.region h).trans (hl (m Set.univ)))

theorem transfer_comp :
    (transfer r M P Q m hm).comp (transfer r M Q R l hl) =
      transfer r M P R (l ∘ m) (transfer_regions_comp P Q R m l hm hl) :=
  transfer_comp_of r M P Q R m l hm hl _ (transfer_regions_comp P Q R m l hm hl) rfl

theorem transfer_comp_linear (x : (Z n r M W).A) :
    (transfer r M P Q m hm).linear ((transfer r M Q R l hl).linear x) =
      (transfer r M P R (l ∘ m) (transfer_regions_comp P Q R m l hm hl)).linear x := by
  rw [← Model.Map.comp_linear, transfer_comp]

theorem transfer_comp_of_linear (t : Set ι → Set τ)
    (ht : ∀ s, R.region (t s) = R.region (t Set.univ) ∩ P.region s)
    (h : t Set.univ = l (m Set.univ)) (x : (Z n r M W).A) :
    (transfer r M P Q m hm).linear ((transfer r M Q R l hl).linear x) =
      (transfer r M P R t ht).linear x := by
  rw [← Model.Map.comp_linear, transfer_comp_of r M P Q R m l hm hl t ht h]

section Keep
variable [Finite ι] [Finite κ]

/-- Parent erasure after transfer agrees with child erasure before transfer. -/
theorem keep_transfer_map (s : Set ι) :
    (P.keep r M s).comp (transfer r M P Q m hm) =
      (transfer r M P Q m hm).comp (Q.keep r M (m s)) := by
  have sub : Q.region (m s) ⊆ Q.region (m Set.univ) := by
    rw [hm s]
    exact Set.inter_subset_left
  let k := sub.trans (transfer_sub P Q m hm)
  have e : Q.region (m s) = Q.region (m s) ∩ Q.region (m Set.univ) :=
    (Set.inter_eq_self_of_subset_left sub).symm
  exact (zPass_comp n r M (Q.region_split _) (transfer_sub P Q m hm)
    (P.region_split s) (P.region_sub s) (Q.region_split _) k (hm s)).trans
      (zPass_comp n r M (Q.region_split (m s)) (Q.region_sub _)
        (Q.region_split _) (transfer_sub P Q m hm) (Q.region_split _) k e).symm

theorem keep_transfer_label (s : Set ι) {k : ℕ} (x : (Z n r M V).obj k) :
    (P.keep r M s).f ((transfer r M P Q m hm).f x) =
      (transfer r M P Q m hm).f ((Q.keep r M (m s)).f x) :=
  congrArg (fun f : Model.Map (Z n r M V) (Z n r M U) => f.f x)
    (keep_transfer_map r M P Q m hm s)

theorem keep_transfer (s : Set ι) (x : (Z n r M V).A) :
    (P.keep r M s).linear ((transfer r M P Q m hm).linear x) =
      (transfer r M P Q m hm).linear ((Q.keep r M (m s)).linear x) := by
  rw [← Model.Map.comp_linear, keep_transfer_map, Model.Map.comp_linear]

end Keep

section Incl
variable [Finite κ]

theorem incl_transfer_to_map (i : U ⊆ D) (j : V ⊆ D) :
    (zIncl n r M i).comp (transfer r M P Q m hm) =
      (zIncl n r M j).comp (Q.keep r M (m Set.univ)) :=
  (zIncl_pass n r M (Q.region_split _) (transfer_sub P Q m hm) i).trans
    (zIncl_pass n r M (Q.region_split _) (Q.region_sub _) j).symm

theorem incl_transfer_to (i : U ⊆ D) (j : V ⊆ D) (x : (Z n r M V).A) :
    (zIncl n r M i).linear ((transfer r M P Q m hm).linear x) =
      (zIncl n r M j).linear ((Q.keep r M (m Set.univ)).linear x) := by
  rw [← Model.Map.comp_linear, incl_transfer_to_map r M P Q m hm i j,
    Model.Map.comp_linear]

/-- Global inclusion reads the used child mask, even when other child
atoms meet the parent carrier. -/
theorem incl_transfer_map :
    (zIncl n r M (Set.subset_univ U)).comp (transfer r M P Q m hm) =
      (zIncl n r M (Set.subset_univ V)).comp (Q.keep r M (m Set.univ)) :=
  incl_transfer_to_map r M P Q m hm (Set.subset_univ _) (Set.subset_univ _)

theorem incl_transfer_label {k : ℕ} (x : (Z n r M V).obj k) :
    (zIncl n r M (Set.subset_univ U)).f ((transfer r M P Q m hm).f x) =
      (zIncl n r M (Set.subset_univ V)).f ((Q.keep r M (m Set.univ)).f x) :=
  congrArg (fun f : Model.Map (Z n r M V) (Z n r M Set.univ) => f.f x)
    (incl_transfer_map r M P Q m hm)

theorem incl_transfer (x : (Z n r M V).A) :
    (zIncl n r M (Set.subset_univ U)).linear ((transfer r M P Q m hm).linear x) =
      (zIncl n r M (Set.subset_univ V)).linear ((Q.keep r M (m Set.univ)).linear x) :=
  incl_transfer_to r M P Q m hm (Set.subset_univ _) (Set.subset_univ _) x

end Incl
end HTRange.Partition
