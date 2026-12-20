import TransportCore.PathsPosStage

/-! The old differential assembled from finite neighboring slices
squares to zero on controlled arrays. It commutes with every position
face, including erasure to the empty tuple. -/

noncomputable section
namespace FiniteOrderTools.Paths.Pos
open Refinement Refinement.Tuples
open Finsupp (single singleAddHom)
open scoped Classical

variable {A X : Type} [AddCommGroup A] {i j k r q w D F R : ℕ} {z : A}

def Generated (P : A → Prop) (z : A) := ∃ m, Terms P m z

lemma cost_entry {P : List X → Prop} {T : A → Prop} {b : Budget X} {u : Row X A}
    (e : Cost P T b u) (l : List X) : Generated T (u l) := by
  induction e with
  | zero => exact ⟨0,Terms.zero⟩
  | @one p h =>
    rw [gen]
    by_cases v : l=p.1
    · rw [v,Finsupp.single_eq_same];exact ⟨1,Terms.single h.2⟩
    rw [Finsupp.single_eq_of_ne v];exact ⟨0,Terms.zero⟩
  | neg _ ih =>
    obtain ⟨m,h⟩ := ih
    rw [Finsupp.neg_apply];exact ⟨m,h.neg⟩
  | add _ _ h k =>
    obtain ⟨m,h⟩ := h
    obtain ⟨n,k⟩ := k
    rw [Finsupp.add_apply];exact ⟨m+n,h.add k⟩
  | raise _ _ ih => exact ih

namespace Stage
variable (S : Stage A)

lemma jump_zero_sum (e : Generated (S.item i r) z) (b : ¬ Near S.reach k i) :
    S.jump k z = 0 := by
  apply AddMonoidHom.mem_ker.mp
  obtain ⟨_,h⟩ := e
  exact h.mem _ (fun _ a => AddMonoidHom.mem_ker.mpr (S.jump_zero a b))

lemma jump_sq_sum (e : Generated (S.item i r) z) (k : ℕ) :
    ∑ j ∈ window S.reach k, S.jump k (S.jump j z) = 0 := by
  obtain ⟨_,h⟩ := e
  induction h with
  | zero => simp
  | single t => exact S.jump_sq t _
  | neg _ ih => simp only [map_neg,Finset.sum_neg_distrib,ih,neg_zero]
  | add _ _ ih ik => simp only [map_add,Finset.sum_add_distrib,ih,ik,zero_add]
  | enlarge _ _ ih => exact ih

lemma raw_square {v : ℕ → A} (h : ∀ i, Generated (S.item i r) (v i)) :
    S.raw (S.raw v) = 0 := by
  funext k
  let a := window S.reach k
  let b := window (S.reach+S.reach) k
  have w : ∀ j ∈ a, S.raw v j = ∑ i ∈ b, S.jump j (v i) := by
    intro j hj
    have d := in_window.mp hj
    rw [raw_eval]
    apply Finset.sum_subset
    · intro i hi;exact in_window.mpr (d.join (in_window.mp hi))
    intro i _ p
    exact S.jump_zero_sum (h i) (mt in_window.mpr p)
  change (∑ j ∈ a, S.jump k (S.raw v j)) = 0
  calc
    _ = ∑ j ∈ a, ∑ i ∈ b, S.jump k (S.jump j (v i)) :=
      Finset.sum_congr rfl fun j hj => by rw [w j hj,map_sum]
    _ = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun i _ => S.jump_sq_sum (h i) k

def faces (X A : Type) [AddCommGroup A] : Family X A →+ Family X A where
  toFun z i := pos X A (z i)
  map_zero' := by funext;simp
  map_add' := by intros;funext;simp

lemma faces_eval (z : Family X A) (k : ℕ) : faces X A z k = pos X A (z k) := rfl

lemma faces_sq (z : Family X A) : faces X A (faces X A z) = 0 := by
  funext k;exact pos_square _

lemma faces_delta (z : Family X A) :
    faces X A (S.delta X z) = S.delta X (faces X A z) := by
  funext k
  rw [faces_eval,S.delta_eval,S.delta_eval,map_sum]
  exact Finset.sum_congr rfl (fun i _ => vertical_chain _ _)

def place (l : List X) (x : ℕ → A) : Family X A := fun i => single l (x i)

lemma delta_place (l : List X) (x : ℕ → A) :
    S.delta X (place l x) = place l (S.raw x) := by
  funext k
  rw [delta_eval]
  change (∑ i ∈ _, vertical X _ (single l (x i))) = singleAddHom l (S.raw x k)
  rw [raw_eval,map_sum]
  exact Finset.sum_congr rfl (fun i _ => vertical_single _ _ _)

lemma faces_place (p : X) (x : ℕ → A) :
    faces X A (place [p] x) = place [] x := by
  funext k;exact pos_point p _

lemma delta_sq {u : Family X A} (h : ∀ i l, Generated (S.item i r) (u i l)) :
    S.delta X (S.delta X u) = 0 := by
  funext k
  apply Finsupp.ext
  intro l
  rw [delta_at]
  have z : (fun i => S.delta X u i l) = S.raw (fun i => u i l) := funext fun i => S.delta_at u i l
  rw [z,S.raw_square (fun i => h i l)];rfl

lemma delta_bottom {u : Family X A} (h : ∀ i l, Generated (S.item i 0) (u i l)) :
    S.delta X u = 0 := by
  funext k
  apply Finsupp.ext
  intro l
  rw [delta_at,raw_eval,Pi.zero_apply,Finsupp.zero_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [jump_val]
  have e : S.d (u i l) = 0 := AddMonoidHom.mem_ker.mp
    ((h i l).choose_spec.mem S.d.ker (fun _ a => AddMonoidHom.mem_ker.mpr (S.bottom _ _ a)))
  rw [e,map_zero]

end Stage
end FiniteOrderTools.Paths.Pos
