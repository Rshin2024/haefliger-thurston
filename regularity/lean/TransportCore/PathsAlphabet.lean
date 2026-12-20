import TransportCore.PathsGrade

/-!
# The integral alphabet of parametrized morphism chains

All arrow slots are unnormalized in path length. Each individual
arrow is a normalized plot chain, free on the surviving cell labels.
-/

noncomputable section
namespace FiniteOrderTools.Paths
open Wall Refinement Finsupp
variable {A K M : Type} [Ring A] [AddCommGroup M] {D : DGA A} {L : Shape D}

structure Alphabet (L : Shape D) (K : Type) where
  atom : K → A
  degree : K → ℕ
  graded : ∀ k, atom k ∈ L.grade (degree k)
  coord : A →+ (K →₀ ℤ)
  index : ∀ k, coord (atom k) = single k 1
  span : ∀ n, L.grade n ≤ AddSubgroup.closure {x | ∃ k, degree k = n ∧ atom k = x}
  all : ∀ a, a ∈ AddSubgroup.closure (Set.range atom)

namespace Alphabet
variable (E : Alphabet L K) {n : ℕ}

def lift (f : K → M) : A →+ M :=
  (Finsupp.linearCombination ℤ f).toAddMonoidHom.comp E.coord

lemma lift_atom (f : K → M) (k : K) : E.lift f (E.atom k) = f k := by
  rw [lift,AddMonoidHom.comp_apply,E.index,LinearMap.toAddMonoidHom_coe,
    Finsupp.linearCombination_single,one_smul]

lemma ext {f g : A →+ M} (h : ∀ k, f (E.atom k) = g (E.atom k)) : f = g := by
  apply AddMonoidHom.ext
  intro x
  exact eq_of_span (fun _ hx => by obtain ⟨k,rfl⟩ := hx;exact h k) (E.all x)

lemma on_grade {f : A →+ M} {a : A} {S : AddSubgroup M} (ha : a ∈ L.grade n)
    (e : ∀ k, E.degree k = n → f (E.atom k) ∈ S) : f a ∈ S := by
  apply map_of_span _ (E.span n ha)
  rintro _ ⟨k,u,rfl⟩;exact e k u

lemma unpack (a : A) : E.lift E.atom a = a :=
  DFunLike.congr_fun (E.ext (f:=E.lift E.atom) (g:=AddMonoidHom.id _)
    (fun k => E.lift_atom _ k)) _

lemma graded_index {a : A} (ha : a ∈ L.grade n) {k : K} (h : k ∈ (E.coord a).support) :
    E.degree k = n := by
  by_contra hn
  have he : E.coord a k = 0 := by
    change ((Finsupp.applyAddHom k).comp E.coord) a = 0
    exact AddSubgroup.mem_bot.mp (E.on_grade ha (fun j hj => AddSubgroup.mem_bot.mpr
      (by rw [AddMonoidHom.comp_apply,E.index]; exact single_eq_of_ne (fun w => hn (w ▸ hj)))))
  exact Finsupp.mem_support_iff.mp h he

end Alphabet

namespace Plots
open Diagram Refinement.Tuples
open scoped Diagram Classical

variable {G H : Type} [Monoid G] [Monoid H] (π : G →* H)

abbrev Label := {c : Cell π // ¬ erased c}

def key (c : Cell π) : Label π →₀ ℤ :=
  if h : erased c then 0 else single ⟨c,h⟩ 1

def read : Chains π →+ (Label π →₀ ℤ) :=
  applyCell (key π) (fun _ h => dite_eq_left h)

lemma read_generator (c : Cell π) : read π (generator c) = key π c :=
  apply_gen _ _ _

lemma read_label (k : Label π) : read π (generator k.val) = single k 1 := by
  rw [read_generator,key,dite_eq_right k.property]

lemma nonempty (k : Label π) : 0 < k.val.1 := by
  rcases k with ⟨⟨n,F⟩,h⟩
  cases n with
  | zero =>
    exact False.elim (h ⟨_,F,whole 0,.inl List.ofFn_zero,(standard F).symm⟩)
  | succ n => exact Nat.succ_pos n

def alphabet : Alphabet (shape π) (Label π) where
  atom k := generator k.val
  degree k := k.val.1 - 1
  graded k := by
    have hn := nonempty π k
    rcases k with ⟨⟨n,F⟩,h⟩
    cases n with
    | zero => exact False.elim ((Nat.lt_irrefl 0) hn)
    | succ n =>
      change generator ⟨n+1,F⟩ ∈ grade π n
      rw [← standard_draw F]
      exact draw_grade _ (whole_grade _)
  coord := read π
  index := read_label π
  span n := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨X,F,v,hv,rfl⟩
    rw [draw_list]
    by_cases e : erased (label F v)
    · rw [erase e];exact AddSubgroup.zero_mem _
    · exact AddSubgroup.subset_closure ⟨⟨_,e⟩,by change v.length-1=n;omega,rfl⟩
  all a := by
    induction a using Diagram.induction with
    | zero => exact AddSubgroup.zero_mem _
    | add _ _ h k => exact AddSubgroup.add_mem _ h k
    | neg _ h => exact AddSubgroup.neg_mem _ h
    | init n F =>
      rw [standard_draw]
      by_cases e : erased (⟨n,F⟩ : Cell π)
      · rw [erase e];exact AddSubgroup.zero_mem _
      · exact AddSubgroup.subset_closure ⟨⟨_,e⟩,rfl⟩

end Plots
end FiniteOrderTools.Paths
