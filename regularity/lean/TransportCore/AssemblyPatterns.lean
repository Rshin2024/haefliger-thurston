import TransportCore.Assembly
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Equality patterns for simultaneous free chains

The sets of slots may be infinite. A finite pattern remembers only
equalities among a finite set of labels. Each fiber therefore admits
a set-theoretic inverse on the labels of the chain.
-/

namespace FiniteOrderTools.Assembly
noncomputable section

variable {I K U V : Type}

def fiber (c : I → K) (k : K) := {i | c i = k}

def Split (P : Set I → Prop) : Prop :=
  ∃ K : Type, ∃ _ : Fintype K, ∃ c : I → K, ∀ k, P (fiber c k)

/-- This also works when the original slot set is empty. -/
theorem Split.collect {P : Set I → Prop} (r : Split P) (empty : P ∅)
    (join : ∀ S T, Disjoint S T → P S → P T → P (S ∪ T)) : P Set.univ := by
  classical
  obtain ⟨K,h,c,p⟩ := r
  have a (s : Finset K) : P {i | c i ∈ s} := by
    induction s using Finset.induction_on with
    | empty => simpa using empty
    | @insert k s hk ih =>
      have e : {i | c i ∈ insert k s} = fiber c k ∪ {i | c i ∈ s} := by
        ext i
        simp [fiber]
      rw [e]
      apply join _ _ _ (p k) ih
      exact Set.disjoint_left.mpr fun i (hi : c i = k) (hs : c i ∈ s) => hk (hi ▸ hs)
  simpa using a Finset.univ

theorem Split.weaken {P Q : Set I → Prop} (r : Split P) (h : ∀ S, P S → Q S) :
    Split Q := by
  obtain ⟨K,f,c,e⟩ := r
  exact ⟨K,f,c,fun k => h _ (e k)⟩

theorem Split.refine {P Q : Set I → Prop} (r : Split P) (s : Split Q)
    (hp : ∀ S T, T ⊆ S → P S → P T) (hq : ∀ S T, T ⊆ S → Q S → Q T) :
    Split (fun S => P S ∧ Q S) := by
  obtain ⟨K,f,c,e⟩ := r
  obtain ⟨L,g,d,a⟩ := s
  refine ⟨K × L,inferInstance,fun i => (c i,d i),fun k => ?_⟩
  exact ⟨hp _ _ (fun _ hi => congrArg Prod.fst hi) (e k.1),
         hq _ _ (fun _ hi => congrArg Prod.snd hi) (a k.2)⟩

namespace Patterns

open FreeAbelianGroup

lemma finite_labels (x : FreeAbelianGroup U) :
    ∃ s : Finset U, ∀ f g : U → V, (∀ i ∈ s, f i = g i) → map f x = map g x := by
  classical
  induction x using FreeAbelianGroup.induction_on with
  | zero => exact ⟨∅,fun _ _ _ => by rw [map_zero,map_zero]⟩
  | of u =>
    refine ⟨{u},fun f g h => ?_⟩
    have e := h u (Finset.mem_singleton_self u)
    exact (map_of f u).trans ((congrArg of e).trans (map_of g u).symm)
  | neg u ih =>
    obtain ⟨s,h⟩ := ih
    exact ⟨s,fun f g a => by rw [map_neg,map_neg,h f g a]⟩
  | add x y ix iy =>
    obtain ⟨s,h⟩ := ix
    obtain ⟨t,k⟩ := iy
    refine ⟨s ∪ t,fun f g a => ?_⟩
    rw [map_add,map_add,h _ _ (fun i hi => a i (Finset.mem_union_left _ hi)),
      k _ _ (fun i hi => a i (Finset.mem_union_right _ hi))]

def rawCut (b : U) (S : Set I) (u : I → U) (i : I) : U := by
  classical
  exact if i ∈ S then u i else b

def read (i : I) : FreeAbelianGroup (I → U) →+ FreeAbelianGroup U :=
  map (fun u => u i)

lemma map_map (f : U → V) (g : K → U) (x : FreeAbelianGroup K) :
    map f (map g x) = map (f ∘ g) x := by
  induction x using FreeAbelianGroup.induction_on with
  | zero => simp
  | of u =>
    exact (congrArg (map f) (map_of g u)).trans
      ((map_of f (g u)).trans (map_of (f ∘ g) u).symm)
  | neg u ih => rw [map_neg,map_neg,map_neg,ih]
  | add _ _ ix iy => rw [map_add,map_add,map_add,ix,iy]

/-- Pointwise cancellation in the unnormalized complex becomes
simultaneous cancellation on the nonempty fibers of one finite split. -/
theorem cancel (b : U) (x : FreeAbelianGroup (I → U)) (h : ∀ i, read i x = 0) :
    Split (fun S : Set I => S.Nonempty → map (rawCut b S) x = 0) := by
  classical
  obtain ⟨s,hs⟩ := finite_labels (V := I → U) x
  let code (i : I) (f g : s) := decide (f.val i = g.val i)
  refine ⟨s → s → Bool,inferInstance,code,?_⟩
  rintro k ⟨i,hi⟩
  let S := fiber code k
  let lift (u : U) : I → U :=
    if he : ∃ f : s, f.val i = u then rawCut b S he.choose.val else fun _ => b
  have agree (f : I → U) (hf : f ∈ s) :
      rawCut b S f = (lift ∘ fun g : I → U => g i) f := by
    have he : ∃ g : s, g.val i = f i := ⟨⟨f,hf⟩,rfl⟩
    dsimp only [Function.comp_apply,lift]
    rw [dite_eq_left he]
    funext j
    by_cases hj : j ∈ S
    · have hc : code j = code i := Eq.trans hj (Eq.symm hi)
      have ee := congrFun (congrFun hc (⟨f,hf⟩ : s)) he.choose
      have ef : f j = he.choose.val j := by
        exact of_decide_eq_true (ee.trans (decide_eq_true he.choose_spec.symm))
      simp [rawCut,hj,ef]
    · simp [rawCut,hj]
  rw [hs _ _ agree,← map_map,show map (fun g : I → U => g i) x = 0 from h i,map_zero]

end Patterns

end
end FiniteOrderTools.Assembly
