import TransportCore.PathsSelectTensor

/-! Admissible projections of selected vertices and the subgroups
with a prescribed object list. -/

noncomputable section
namespace FiniteOrderTools.Paths
open Wall Refinement Finsupp

variable {I J K M A : Type} [AddCommGroup M] [Ring A]
  {D : DGA A} {L : Shape D} {h : I → ℕ} {π : J → I} {xs ts : List I}
  {ys : List J} {i : I} {y : J}

def Strict (h : I → ℕ) (xs : List I) := xs.Pairwise (fun u v => h v < h u)
def Safe (keep : I → Prop) (xs : List I) := xs.Pairwise (fun u v => keep u → keep v)

structure Align (h : I → ℕ) (π : J → I) (xs : List I) (ys : List J) : Prop where
  inside : ∀ y ∈ ys, π y ∈ xs
  order : ys.Pairwise (fun u v => h (π v) ≤ h (π u))

lemma Strict.tail (s : Strict h (i::xs)) : Strict h xs := (List.pairwise_cons.mp s).2
lemma Strict.next (s : Strict h (i::xs)) : ∀ x ∈ xs, h x < h i := (List.pairwise_cons.mp s).1
lemma Strict.sublist (s : Strict h xs) (e : ts.Sublist xs) : Strict h ts :=
  List.Pairwise.sublist e s

lemma Safe.tail {keep : I → Prop} (s : Safe keep (i::xs)) : Safe keep xs :=
  (List.pairwise_cons.mp s).2
lemma Safe.next {keep : I → Prop} (s : Safe keep (i::xs)) : ∀ x ∈ xs, keep i → keep x :=
  (List.pairwise_cons.mp s).1
lemma Safe.sublist {keep : I → Prop} (s : Safe keep xs) (e : ts.Sublist xs) : Safe keep ts :=
  List.Pairwise.sublist e s

namespace Align

lemma nil (h : I → ℕ) (π : J → I) (xs : List I) : Align h π xs [] := by
  constructor <;> simp

lemma head (e : Align h π xs (y::ys)) : π y ∈ xs := e.inside y (by simp)

lemma tail (e : Align h π xs (y::ys)) : Align h π xs ys :=
  ⟨fun _ hv => e.inside _ (List.mem_cons_of_mem _ hv),(List.pairwise_cons.mp e.order).2⟩

lemma none (e : Align h π (i::xs) (y::ys)) (s : Strict h (i::xs)) (w : π y ≠ i) :
    ∀ j ∈ y::ys, π j ≠ i := by
  have d := s.next (π y) ((List.mem_cons.mp e.head).resolve_left w)
  intro j hj
  rcases List.mem_cons.mp hj with rfl|u
  · exact w
  have a : h (π j) ≤ h (π y) := (List.pairwise_cons.mp e.order).1 j u
  intro v;rw [v] at a;omega

lemma drop (e : Align h π (i::xs) ys) (w : ∀ j ∈ ys, π j ≠ i) : Align h π xs ys :=
  ⟨fun j u => (List.mem_cons.mp (e.inside _ u)).resolve_left (w j u),e.order⟩

lemma widen (e : Align h π ts ys) (t : ts.Sublist xs) : Align h π xs ys :=
  ⟨fun _ u => t.subset (e.inside _ u),e.order⟩

lemma ident (s : Strict h xs) (e : ts.Sublist xs) : Align h id xs ts :=
  ⟨fun _ a => e.subset a,(List.Pairwise.sublist e s).imp fun a => le_of_lt a⟩

lemma unique (s : Strict h xs) (u : i ∈ xs) {j : I} (v : j ∈ xs) (e : h i = h j) :
    i = j := by
  induction xs with
  | nil => simp at u
  | cons x xs ih =>
    rcases List.mem_cons.mp u with rfl|a
    · rcases List.mem_cons.mp v with rfl|b
      · rfl
      · have d := s.next j b;omega
    rcases List.mem_cons.mp v with rfl|b
    · have d := s.next i a;omega
    exact ih s.tail a b

lemma inherit {R : I → I → Prop} (s : Strict h xs) (r : xs.Pairwise R)
    (x z : I) (hx : x ∈ xs) (hz : z ∈ xs) (le : h z ≤ h x) : x = z ∨ R x z := by
  induction xs with
  | nil => simp at hx
  | cons i xs ih =>
    rcases List.mem_cons.mp hx with rfl|a
    · rcases List.mem_cons.mp hz with rfl|b
      · exact .inl rfl
      · exact .inr ((List.pairwise_cons.mp r).1 _ b)
    rcases List.mem_cons.mp hz with rfl|b
    · have d := s.next _ a;omega
    exact ih s.tail (List.pairwise_cons.mp r).2 a b

lemma along {R : I → I → Prop} (e : Align h π xs ys) (s : Strict h xs)
    (r : xs.Pairwise R) (refl : ∀ i, R i i) :
    ys.Pairwise (fun x y => R (π x) (π y)) := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih e.tail⟩
    intro j hj
    rcases inherit s r _ _ e.head (e.tail.inside j hj) ((List.pairwise_cons.mp e.order).1 _ hj)
      with eq|u
    · rw [eq];exact refl _
    exact u

lemma safe {keep : I → Prop} (e : Align h π xs ys) (s : Strict h xs) (r : Safe keep xs) :
    Safe (keep ∘ π) ys := e.along s r (fun _ => id)

end Align

def line (K M : Type) [AddCommGroup M] (xs : List I) : AddSubgroup (Chain I K M) :=
  held M (fun p => vertices p = xs)

lemma line_single (p : Key I K) (z : M) : single p z ∈ line K M (vertices p) := 
  held_single (i:=p) (P:=fun q => vertices q = vertices p) rfl z

lemma root_line (K : Type) (i : I) (z : M) : root K i z ∈ line K M [i] :=
  line_single (i,[]) z

lemma gate_line (K : Type) (keep : I → Prop) (i : I) (z : M) :
    gate K keep i z ∈ line K M [i] := by
  classical
  unfold gate;split
  · exact root_line _ _ _
  · rw [AddMonoidHom.zero_apply];exact AddSubgroup.zero_mem _

lemma post_line {V : Type} [AddCommGroup V] (f : M →+ V) {u : Chain I K M}
    (e : u ∈ line K M xs) : post I K f u ∈ line K V xs := post_held f e

namespace Alphabet
variable (E : Alphabet L K)

lemma prepend_line (i : I) (a : A) {u : Chain I K M} (e : u ∈ line K M xs) :
    E.prepend i a u ∈ line K M (i::xs) := by
  apply E.prepend_mem
  intro k _ p hp
  exact held_single (by rw [vertices_step,e p hp]) _

lemma via_hit_line (π : J → I) (keep : J → Prop) {y : J} (j : J) (ys : List J)
    (a : A) {u : Chain I K M} (e : u ∈ line K M (π y::xs)) :
    E.via π keep j (y::ys) a u = E.prepend j a (E.via π keep y ys 1 u) := by
  apply each_eq (E.via π keep j (y::ys) a) ((E.prepend j a).comp (E.via π keep y ys 1))
  intro p hp
  exact E.via_hit π keep (List.cons.inj (e p hp)).1.symm _ _ _ _

end Alphabet
end FiniteOrderTools.Paths
