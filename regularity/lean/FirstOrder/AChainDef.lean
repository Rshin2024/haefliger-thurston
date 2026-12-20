import FirstOrder.AFits
import FirstOrder.APackedDef

/-! The additive extension of packing preserves both chain degree and reduction. -/

noncomputable section
namespace HTFirst.A
open FiniteTransport FiniteOrderTools.Placement.Linear FiniteOrderTools.Refinement

variable {n k : ℕ} {I T : Type}

/-- On generators outside the fitted subgroup the extension still has a value.
The face identities will only be used on the fitted subgroup. -/
def pack (L : Place n I T) : (X n (I × T)).A →+ (X n I).A :=
  FreeAbelianGroup.lift fun u =>
    Model.gen (M := X n I) (n := u.1) (packed L (k := u.1) u.2)

@[simp] lemma pack_gen (L : Place n I T) (x : Arr n (I × T) k) :
    pack L (Model.gen (M := X n (I × T)) (n := k) x) =
      Model.gen (M := X n I) (n := k) (packed L x) :=
  FreeAbelianGroup.lift_apply_of _ _

lemma pack_gen_obj (L : Place n I T) (x : (X n (I × T)).obj k) :
    pack L (Model.gen x) = Model.gen (M := X n I) (n := k) (packed L (k := k) x) :=
  pack_gen L (k := k) x

lemma pack_red (L : Place n I T) (x : Arr n (I × T) k) :
    pack L (Model.red (M := X n (I × T)) (n := k) x) =
      Model.red (M := X n I) (n := k) (packed L x) := by
  unfold Model.red
  rw [map_sub, pack_gen L x, pack_gen_obj L]
  change _ - Model.gen (M := X n I) (n := k) (packed L (base n (I × T) k)) = _
  rw [packed_base L]
  rfl

lemma pack_block (L : Place n I T) {z : (X n (I × T)).A}
    (hz : z ∈ (X n (I × T)).block k) : pack L z ∈ (X n I).block k := by
  apply map_of_span _ hz
  rintro _ ⟨x,rfl⟩
  rw [pack_gen_obj]
  exact Model.gen_mem (M := X n I) _

lemma pack_grade (L : Place n I T) {z : (X n (I × T)).A}
    (hz : z ∈ (X n (I × T)).grade k) : pack L z ∈ (X n I).grade k := by
  apply map_of_span _ hz
  rintro _ ⟨x,rfl⟩
  rw [pack_red L (k := k) x]
  exact Model.red_mem (M := X n I) _

end HTFirst.A
