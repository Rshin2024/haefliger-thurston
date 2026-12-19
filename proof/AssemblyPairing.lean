import AssemblyMatching
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Set

/-!
# Input arrays in a simultaneous intersection of kernels

Pairing the terms after each projection is sufficient when agreement
on one part, with the common witness for that mark, implies equality
of the corresponding simultaneous projected labels. The permutation
may depend on the slot and the mark. Padding by identical labels
allows a single bound on the number of positive and negative terms.
-/

namespace HaefligerThurston.Assembly
noncomputable section
open FreeAbelianGroup

variable {I J K U T W G V : Type} [Fintype K] [AddCommGroup G] [AddCommGroup V]

namespace Pairing

/-- Equality as integral free chains gives a permutation matching the
positive occurrences with negative occurrences, including repetitions. -/
theorem permutation (f g : K → T) (h : ∑ k, of (f k) = ∑ k, of (g k)) :
    ∃ e : Equiv.Perm K, ∀ k, f k = g (e k) := by
  classical
  have count (t : T) : Fintype.card {k // f k = t} = Fintype.card {k // g k = t} := by
    let read := lift (fun v : T => if v = t then (1 : ℤ) else 0)
    have a := congrArg read h
    simp only [read,map_sum,lift_apply_of,Finset.sum_ite,Finset.sum_const_zero,
      add_zero,Finset.sum_const,nsmul_eq_mul,mul_one] at a
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact Int.ofNat_inj.mp a
  let e (t : T) := Fintype.equivOfCardEq (count t)
  let p := ((Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight e)).trans
    (Equiv.sigmaFiberEquiv g)
  exact ⟨p,fun k => (e (f k) (⟨k,rfl⟩ : {z // f z = f k})).property.symm⟩

/-- Here the pointwise projection equalities refer to a fixed uniform
witness. Equality in the individual unrestricted quotients would not
supply the simultaneous agreement condition below. -/
structure Marks (I J U T W : Type) where
  base : U
  point : J → I → U → T
  whole : J → (I → U) → W
  uniform : ∀ j S (f g : I → U), (∀ i ∈ S, point j i (f i) = point j i (g i)) →
    whole j (Patterns.rawCut base S f) = whole j (Patterns.rawCut base S g)

namespace Marks

variable (M : Marks I J U T W) (f g : K → I → U)

def raw (S : Set I) : FreeAbelianGroup (I → U) :=
  ∑ k, (of (Patterns.rawCut M.base S (f k)) - of (Patterns.rawCut M.base S (g k)))

def mark (j : J) : FreeAbelianGroup (I → U) →+ FreeAbelianGroup W :=
  lift (fun u => of (M.whole j u))

def balanced : Prop := ∀ i j,
  ∑ k, of (M.point j i (f k i)) = ∑ k, of (M.point j i (g k i))

/-- A single finite partition works for the full intersection of all
the marked kernels even if their pairings disagree. -/
theorem simultaneous [Fintype J] (h : M.balanced f g) :
    Split (fun S : Set I => ∀ j, M.mark j (M.raw f g S) = 0) := by
  classical
  choose e he using fun i j =>
    permutation (fun k => M.point j i (f k i)) (fun k => M.point j i (g k i)) (h i j)
  refine ⟨J → Equiv.Perm K,inferInstance,e,?_⟩
  intro b j
  have eq (k : K) : M.whole j (Patterns.rawCut M.base (fiber e b) (f k)) =
      M.whole j (Patterns.rawCut M.base (fiber e b) (g (b j k))) := by
    apply M.uniform
    intro i hi
    rw [← show e i = b from hi]
    exact he _ _ _
  simp only [mark,raw,map_sum,map_sub,lift_apply_of,Finset.sum_sub_distrib,eq]
  exact sub_eq_zero.mpr (Equiv.sum_comp (b j) (fun k => of (M.whole j
    (Patterns.rawCut M.base (fiber e b) (g k)))))

variable {L : Slots I G V} {n : ℕ}

/-- The appropriate raw and normalized chain operations in degree n.
The admission statement is on raw free chains with literal simultaneous
kernel conditions, before any slotwise projection. -/
structure Normalization (M : Marks I J U T W) (L : Slots I G V) (n : ℕ) where
  allowed : Set (I → U)
  normalize : FreeAbelianGroup (I → U) →+ V
  atSlot : I → U → G
  coordinate : ∀ u ∈ allowed, ∀ i, L.eval (normalize (of u)) i = atSlot i (u i)
  enter : ∀ v ∈ AddSubgroup.closure (of '' allowed), (∀ j, M.mark j v = 0) →
    normalize v ∈ L.X.chain n

variable {M : Marks I J U T W} (N : M.Normalization L n)

def entries (i : I) : G := ∑ k, (N.atSlot i (f k i) - N.atSlot i (g k i))

def Columns : Prop := ∀ (S : Set I) k,
  Patterns.rawCut M.base S (f k) ∈ N.allowed ∧ Patterns.rawCut M.base S (g k) ∈ N.allowed

lemma eval_raw (a : Columns f g N) (S : Set I) :
    L.eval (N.normalize (M.raw f g S)) = clip S (entries f g N) := by
  classical
  funext i
  rw [raw,map_sum,map_sum,Finset.sum_apply,clip_apply]
  simp only [map_sub,Pi.sub_apply]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi,entries]
    apply Finset.sum_congr rfl
    intro k _
    rw [N.coordinate _ (a S k).1,N.coordinate _ (a S k).2]
    simp [Patterns.rawCut,hi]
  · rw [ite_eq_right hi]
    apply Finset.sum_eq_zero
    intro k _
    rw [N.coordinate _ (a S k).1,N.coordinate _ (a S k).2]
    simp [Patterns.rawCut,hi]

/-- Actual membership in the restricted array group. -/
theorem in_arrays [Fintype J] (a : Columns f g N) (h : M.balanced f g) :
    entries f g N ∈ L.Q.chain n := by
  let P (S : Set I) := clip S (entries f g N) ∈ L.Q.chain n
  have parts : Split P := by
    apply (M.simultaneous f g h).weaken
    intro S hs
    have ok : M.raw f g S ∈ AddSubgroup.closure (of '' N.allowed) := by
      apply sum_mem
      intro k _
      apply AddSubgroup.sub_mem
      · exact AddSubgroup.subset_closure ⟨_,(a S k).1,rfl⟩
      · exact AddSubgroup.subset_closure ⟨_,(a S k).2,rfl⟩
    exact ⟨_,N.enter _ ok hs,eval_raw f g N a S⟩
  have emp : P ∅ := by
    have e : clip ∅ (entries f g N) = 0 := by ext i; simp [clip_apply]
    unfold P; rw [e]; exact AddSubgroup.zero_mem _
  have all := parts.collect emp (by
    intro S T d hs ht
    unfold P
    rw [clip_union d]
    exact AddSubgroup.add_mem _ hs ht)
  have e : clip Set.univ (entries f g N) = entries f g N := by ext i; simp [clip_apply]
  unfold P at all
  rwa [e] at all

end Marks

end Pairing
end
end HaefligerThurston.Assembly
