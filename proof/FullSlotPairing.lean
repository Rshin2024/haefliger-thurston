import FullSlotStageSlots
import AssemblyPairing

/-!
# A single finite partition for all signed pairing equations

A pair relation may carry uniform margin and support data. Only pairs
within a common fiber have to induce equal simultaneous observations.
The permutations for different tests and slots can be unrelated.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Set Assembly FreeAbelianGroup
open scoped Classical

variable {M : Model} {A : Action M} {I E B J K Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Full I E B J A}
  {n : ℕ} [Fintype K]

def signed (M : Model) (x y : K → M.obj n) :=
  ∑ k, (gen (M:=M) (x k) - gen (M:=M) (y k))

lemma signed_grade (x y : K → M.obj n) : signed M x y ∈ M.grade n := by
  apply AddSubgroup.sum_mem
  intro i _
  have e : gen (x i) - gen (y i) = red (x i) - red (y i) := by
    rw [red,red,sub_sub_sub_cancel_right]
  rw [e]
  exact AddSubgroup.sub_mem _ (red_mem _) (red_mem _)

lemma signed_map {N : Model} (F : Map M N) (x y : K → M.obj n) :
    F.linear (signed M x y) = signed N (F.f ∘ x) (F.f ∘ y) := by
  simp only [signed,map_sum,map_sub,Map.linear_gen,Function.comp_def]

lemma signed_ker (T : Test A) (x y : K → M.obj n) (e : Equiv.Perm K)
    (h : ∀ k, T.same (x k) (y (e k))) : signed M x y ∈ T.ker n := by
  have g : signed M x y = signed M x (y ∘ e) := by
    simp only [signed,Finset.sum_sub_distrib,Function.comp_def]
    rw [Equiv.sum_comp e (fun k => gen (y k))]
  rw [g]
  exact AddSubgroup.sum_mem _ (fun k _ => pair_gen (R:=T.same) (h k))

def Equations.atMark (Q : Equations A J) : Option J → Test A
  | none => Q.compact
  | some j => Q.sheet j

lemma Equations.observed_iff (Q : Equations A J) {z : M.A} :
    z ∈ Q.observed.fit n ↔ ∀ j, z ∈ (Q.atMark j).ker n :=
  ⟨fun h j => by cases j with
                    | none => exact h.1
                    | some j => exact AddSubgroup.mem_iInf.mp h.2 j,
    fun h => ⟨h none,AddSubgroup.mem_iInf.mpr (fun j => h (some j))⟩⟩

namespace Splicing

variable (U : Splicing D) (Q : Equations D.action J) (x y : K → D.Entry n)

def Uniform (R : Option J → I → K → K → Prop) :=
  ∀ (S : Set I) j k l, (∀ i ∈ S, R j i k l) →
    (Q.atMark j).same ((U.mask S).f (x k)) ((U.mask S).f (y l))

theorem paired [Finite J] {R : Option J → I → K → K → Prop}
    (h : U.Uniform Q x y R)
    (m : ∀ i j, ∃ e : Equiv.Perm K, ∀ k, R j i k (e k)) :
    Assembly.Split (fun S => (U.mask S).linear (signed D.model x y) ∈ Q.observed.fit n) := by
  let _ := Fintype.ofFinite J
  choose c hc using m
  refine ⟨Option J → Equiv.Perm K,inferInstance,c,?_⟩
  intro b
  rw [signed_map,Q.observed_iff]
  intro j
  apply signed_ker _ _ _ (b j)
  intro k
  apply h _ j k (b j k)
  intro i hi
  rw [← show c i = b from hi]
  exact hc i j k

theorem balanced [Finite J] (u v : Option J → I → K → Y)
    (h : U.Uniform Q x y (fun j i k l => u j i k = v j i l))
    (m : ∀ i j, ∑ k, of (u j i k) = ∑ k, of (v j i k)) :
    Assembly.Split (fun S => (U.mask S).linear (signed D.model x y) ∈ Q.observed.fit n) :=
  U.paired Q x y h (fun i j => Assembly.Pairing.permutation _ _ (m i j))

end Splicing
end HaefligerThurston.FiniteSlot
