import Family.MCard
import Family.MGroup

/-! Cardinal bounds for compactly supported C^(d+1) subgroups in dimension 2d. -/
noncomputable section
namespace HTFamily.M
open Cardinal

variable {d : ℕ} [NeZero d]
theorem subgroup_card {S : Subgroup (D d)} (hs : S ≤ compactGroup d) :
    #↥S ≤ #(ℕ → Bool) :=
  continuous_card (fun f : S => (f.val : E d → E d))
    (fun f => (hs f.property).1.continuous)
    (fun _ _ h => Subtype.ext (Equiv.ext (congrFun h)))

section
variable (R : Type) [CommRing R] [Infinite R] [Countable R]

open groupHomology in
theorem group_homology_card {S : Subgroup (D d)} (hs : S ≤ compactGroup d) :
    #↥(groupHomology (Rep.trivial R ↥S R) 2) ≤ #(ℕ → Bool) := by
  have hc : #(↥S × ↥S) ≤ #(ℕ → Bool) := by
    rw [mk_prod, lift_id]
    exact (mul_le_mul' (subgroup_card hs) (subgroup_card hs)).trans_eq
      (mul_eq_self countable_bound)
  let A := Rep.trivial R ↥S R
  have hp : Function.Surjective (H2π A).hom :=
    fun z => H2_induction_on (A := A)
      (C := fun x => ∃ y, (H2π A).hom y = x) z fun y => ⟨y,rfl⟩
  have hm : #(cycles₂ A) ≤ #(↥S × ↥S →₀ R) :=
    mk_le_of_injective (f := fun z : cycles₂ A => z.val) Subtype.val_injective
  exact (mk_le_of_surjective hp).trans (hm.trans (finsupp_card R hc))


end
end HTFamily.M

