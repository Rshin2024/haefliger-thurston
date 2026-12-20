import FirstOrder.GTime
import TransportCore.PathsPosCodec

/-!
# Splitting the two time labels

Read both coordinates at the selected time. A free generator is encoded
by one symbol for its reduced version, except that the base generator
contributes zero. This gives one additive codec on the entire ambient group.
-/
noncomputable section
namespace HTFirst.Time
open FiniteOrderTools Placement.Linear Paths.Pos Refinement.Tuples
open scoped Classical

section Code
variable {B : Type} [AddCommGroup B]

private def symbol (b : B) : B →₀ ℤ :=
  if b = 0 then 0 else Finsupp.single b 1

private lemma split_symbols {P : B → Prop} {m : ℕ} (hm : 1 ≤ m)
    (L : B →+ B →₀ ℤ) (hL : ∀ x, P x → L x = symbol x) :
    Splits P P m := by
  intro S h
  refine ⟨L,fun x hx => ?_⟩
  rw [hL x (h x hx),symbol]
  split
  · rename_i he
    exact ⟨(map_zero _).trans he.symm, Terms.empty⟩
  · exact ⟨(linear_one _ _).trans (one_smul _ _),
      (Terms.single ⟨x,h x hx,rfl⟩).enlarge hm⟩

variable {M : Model} {k : ℕ}

private def encode (j : M.A →+ B) : M.A →+ B →₀ ℤ :=
  FreeAbelianGroup.lift (fun x : Σ k, M.obj k =>
    symbol (j (Model.red (M := M) x.2)))

private lemma encode_gen (j : M.A →+ B) (x : M.obj k) :
    encode j (Model.gen x) = symbol (j (Model.red x)) :=
  FreeAbelianGroup.lift_apply_of _ _

private lemma encode_red (j : M.A →+ B) (x : M.obj k) :
    encode j (Model.red x) = symbol (j (Model.red x)) := by
  rw [Model.red, map_sub, encode_gen, encode_gen, Model.red_base, map_zero,
    show symbol (0 : B) = 0 from ite_eq_left rfl, sub_zero]
  rfl

private lemma encode_left (v h : M.A →+ B) (x : M.obj k) :
    ((encode v).coprod (encode h)) (Model.red x,0) = symbol (v (Model.red x)) := by
  rw [AddMonoidHom.coprod_apply, encode_red, map_zero, add_zero]

private lemma encode_right (v h : M.A →+ B) (x : M.obj k) :
    ((encode v).coprod (encode h)) (0,Model.red x) = symbol (h (Model.red x)) := by
  rw [AddMonoidHom.coprod_apply, map_zero, encode_red, zero_add]

end Code

/-- A splittable label symbol at every active time, including the base simplex. -/
theorem split {n : ℕ} {I : Type} (p i r : ℕ) :
    Splits (@Item n I p i r) (@Item n I p i r) (p+4) := by
  let v : (X n I).A →+ A n I := V i
  let h : (X n I).A →+ A n I := H i
  let L := (encode (M := X n I) v).coprod (encode (M := X n I) h)
  apply split_symbols (by omega) (L.comp (Finsupp.applyAddHom i))
  intro y hy
  rcases hy with ⟨_, ⟨x,_,rfl⟩ | ⟨k,_,x,_,rfl⟩⟩
  · change L (Finsupp.single i (Model.red (M := X n I) x,0) i) = _
    rw [Finsupp.single_eq_same]
    exact encode_left v h x
  · change L (Finsupp.single i (0,Model.red (M := X n I) x) i) = _
    rw [Finsupp.single_eq_same]
    exact encode_right v h x

end HTFirst.Time

