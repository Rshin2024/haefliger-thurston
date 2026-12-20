import Range.BRestrict

/-! Restriction to a clopen subcarrier followed by inclusion into another carrier. -/
noncomputable section
namespace HTRange
open FiniteOrderTools.Placement.Linear FiniteTransport

variable {n r k : ℕ} {U V W S T D : Set (E n)}

private theorem pass_map_ext {L K : Model} {f g : Model.Map L K}
    (e : ∀ k (x : L.obj k), f.f x = g.f x) : f = g := by
  cases f
  cases g
  congr 1
  funext k x
  exact e k x

/-- Only the part of the source selected by the split is passed along. -/
def zPass (n r : ℕ) (M : Marks) {U V S : Set (E n)} (h : Split U S) (i : S ⊆ V) :
    Model.Map (Z n r M U) (Z n r M V) :=
  (zIncl n r M i).comp (zRestrict n r M h)

private theorem pass_at (x : XObj n r U k) (h : Split U S) (i : S ⊆ V)
    (t : Δ k) (a : E n) [Decidable (a ∈ S)] :
    ((x.restrict h).incl i).val.val t a = if a ∈ S then x.val.val t a else a := by
  by_cases ha : a ∈ S
  · rw [ite_eq_left ha]
    exact x.restrict_in h t ha
  · rw [ite_eq_right ha]
    exact x.restrict_out h t ha

private theorem pass_twice (x : XObj n r U k)
    (h : Split U S) (i : S ⊆ V) (g : Split V T) (j : T ⊆ W)
    (l : Split U D) (k' : D ⊆ W) (e : D = S ∩ T) :
    ((((x.restrict h).incl i).restrict g).incl j) = (x.restrict l).incl k' := by
  classical
  apply XObj.ext
  intro t
  apply Equiv.ext
  intro a
  rw [pass_at, pass_at, pass_at]
  by_cases ha : a ∈ S <;> simp [e, ha]

/-- Two successive transfers keep precisely the intersection of their selected regions. -/
theorem zPass_comp (n r : ℕ) (M : Marks) {U V W S T D : Set (E n)}
    (h : Split U S) (i : S ⊆ V) (g : Split V T) (j : T ⊆ W)
    (l : Split U D) (k' : D ⊆ W) (e : D = S ∩ T) :
    (zPass n r M g j).comp (zPass n r M h i) = zPass n r M l k' := by
  apply pass_map_ext
  intro k x
  change ZObj n r M U k at x
  induction x using Quotient.inductionOn with
  | _ y =>
    have he : ((((y.restrict h).incl i).restrict g).incl j) = (y.restrict l).incl k' :=
      YObj.ext (pass_twice y.base h i g j l k' e)
        fun b t => pass_twice (y.entry b t) h i g j l k' e
    exact congrArg YObj.cls he

/-- Postcomposing a transfer by any inclusion only changes its final carrier. -/
theorem zIncl_pass (n r : ℕ) (M : Marks) {U V W S : Set (E n)}
    (h : Split U S) (i : S ⊆ V) (j : V ⊆ W) :
    (zIncl n r M j).comp (zPass n r M h i) = zPass n r M h (i.trans j) := by
  apply pass_map_ext
  intro k x
  change ZObj n r M U k at x
  induction x using Quotient.inductionOn with
  | _ _ => rfl

end HTRange
