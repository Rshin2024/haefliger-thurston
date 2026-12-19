import BridgeShort

/-! Choose a representative among source terms whenever the
component meets them. All choices are shared across a component. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open scoped Classical
variable {D : Type} {R : D → D → Prop} {u v y z : D} {n m k : ℕ}

namespace Walk

def part (R : D → D → Prop) (S : Set D) (u : D) := {y | y ∈ S ∧ same R u y}

def pick (R : D → D → Prop) (S : Set D) (u : D) :=
  if a : (part R S u).Nonempty then a.choose else representative R u

lemma part_eq (S : Set D) (e : same R u v) : part R S u = part R S v := by
  ext a
  exact ⟨fun t => ⟨t.1,same_trans (same_symm e) t.2⟩,fun t => ⟨t.1,same_trans e t.2⟩⟩

lemma pick_eq (S : Set D) (e : same R u v) : pick R S u = pick R S v := by
  rw [pick,pick,part_eq S e,constant e]

lemma in_part (R : D → D → Prop) {S : Set D} (v : u ∈ S) :
    pick R S u ∈ S ∧ same R u (pick R S u) := by
  have h : (part R S u).Nonempty := ⟨u,v,same_refl R u⟩
  rw [pick,dite_eq_left h]
  exact h.choose_spec

end Walk
end HaefligerThurston.Wall.Tuples.Bridge
