import WallTestContraction

/-! A slot condition independent of the height cutoff. A nondegenerate
label may be read back literally from its vertex chain. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {F G I J : Type} [Monoid F] [Monoid G] {h : I → ℕ} {l : J → ℕ}
    {n m p q d r k u v : ℕ} 

namespace Test
variable {C : Cluster G} {L : List (Label G)} {i : Label G}
    {x : Bar (Label G) (Normal G)} {a : Normal G}


def singleTest (C : Cluster G) : Test (List (Label G)) G where
  cloud := C
  label k l := ∀ j ∈ l, ∃ U, C.good k U ∧ ∀ g ∈ j.val, g ∈ U
  weaken e u j h := by
    obtain ⟨U,b,c⟩ := u j h
    exact ⟨U,C.weaken e b,c⟩

lemma raw_label {l : List G} (e : simplex i.val = simplex l) : i.val = l := by
  have a := congrArg (coords G) e
  rw [coords_simplex,coords_simplex,select,dite_eq_left i.property,select] at a
  have r := congrArg (fun v : Label G →₀ ℤ => v i) a
  rw [single_eq_same] at r
  split at r
  · rename_i h
    by_contra w
    rw [single_eq_of_ne (show i ≠ ⟨l,h⟩ from fun t => w (congrArg Subtype.val t))] at r
    contradiction
  · rw [zero_apply] at r
    contradiction

lemma label_bound (b : (grading G).height L ≤ p) (e : i ∈ L) : dim i ≤ p := by
  induction L generalizing p with
  | nil => contradiction
  | cons j l ih =>
    rw [Grading.height_cons] at b
    rcases List.mem_cons.mp e with rfl|w
    · change dim i +1+ _ ≤ p at b
      omega
    · exact ih (by omega) w

def shifted (k : ℕ) (C : Cluster G) : Cluster G where
  good r := C.good (k+r)
  unit _ := C.unit _
  weaken e u := C.weaken (Nat.add_le_add_left e _) u
  mult a b := C.mult a b

def leafPrice (p : ℕ) : Price where
  w i := allowance 0 (p+i)
  plus i := (pricing 0).plus (p+i)
  times i := (pricing 0).times (p+i)
  one i := (pricing 0).one (p+i)

def leafMenu (p : ℕ) : Menu (leafPrice p) where
  depth i := 2^(p+i)
  plus i := (poly 0).plus (p+i)
  times i := (poly 0).times (p+i)
  faces i := (poly 0).faces (p+i)
  shuffles i := (poly 0).shuffles (p+i)

lemma leaf_ok (u : (singleTest C).label k L) (e : (grading G).height L ≤ p) :
    (shifted k C).listOK (leafMenu p) 0 L := by
  intro i h
  obtain ⟨U,b,a⟩ := u i h
  exact ⟨U,dim i,b,(label_bound e h).trans Nat.lt_two_pow_self.le,i.val,label_size i,a,rfl⟩

end Test
end HaefligerThurston.Wall.Tuples
