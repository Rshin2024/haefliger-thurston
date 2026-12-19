import TailEdge

/-!
# Degree, filtration, and relative membership of the edge shuffle
-/

namespace HaefligerThurston.Tail

open Refinement Refinement.Tuples Bar

noncomputable section

variable {X Y Z E G H K Q : Type} [Group E] [Group G] [Group H] [Group K] [Group Q]

lemma steps_bound (f : X → Y) (xs : List X) : steps f xs ≤ xs.length - 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      rw [steps_cons]
      simp only [List.length_cons] at ih ⊢
      unfold jump
      split <;> omega

theorem repeated_of_steps (f : X → Y) {xs : List X} (h : steps f xs + 1 < xs.length) :
    Degenerate (xs.map f) := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    cases xs with
    | nil => simp at h
    | cons y ys =>
      by_cases e : f x = f y
      · rw [List.map_cons,List.map_cons,e]
        exact Degenerate.repeated _ _
      · rw [steps_cons,jump_ne e,List.length_cons] at h
        exact Degenerate.extend _ (ih (by omega))

theorem steps_shuffle (f : Y → Z) {xs : List X} {ys : List Y} {us : List (X × Y)}
    (h : Path xs ys us) : steps (f ∘ Prod.snd) us = steps f ys := by
  induction h with
  | last => rfl
  | first x y p ih =>
    cases p <;> rw [steps_cons] <;>
      simp only [Function.comp_apply,jump_same,zero_add] <;> exact ih
  | second x y p ih =>
    cases p <;> rw [steps_cons,steps_cons f,ih] <;> rfl

namespace Bar

variable {n : ℕ}

theorem push_grade (f : G →* H) {z : Bar G} (hz : z ∈ grade G n) :
    push f z ∈ grade H n := by
  apply map_of_span _ hz
  rintro w ⟨xs,l,rfl⟩
  rw [push_gen]
  exact gen_grade (by rw [List.length_map,l])

theorem diff_grade {z : Bar G} (hz : z ∈ grade G (n+1)) : diff G z ∈ grade G n := by
  apply map_of_span _ hz
  rintro w ⟨xs,l,rfl⟩
  rw [diff_gen]
  apply map_words _ (faces_words xs)
  intro us hu
  rw [raw_word]
  have e := hu.length
  exact gen_grade (by omega)

lemma grade_level (f : G → Y) {z : Bar G} (hz : z ∈ grade G n) :
    z ∈ level f (n+1) := by
  apply (AddSubgroup.closure_le _).mpr _ hz
  rintro w ⟨xs,l,rfl⟩
  have e := steps_bound f xs
  exact gen_level (by omega)

theorem positive_low_projection (f : G →* H) {m : ℕ} {xs : List G}
    (h : steps f xs < m) (l : m < xs.length) : push f (gen xs) = 0 := by
  rw [push_gen]
  exact gen_degenerate (repeated_of_steps f (by omega))

end Bar

namespace Chart

lemma steps_edge (x : Q) {xs : List K} {vs : List (K × Q)}
    (h : Path xs [x,1] vs) : steps (second K Q) vs < 2 := by
  have e : steps (second K Q) vs = jump x 1 + 0 := steps_shuffle id h
  rw [e]
  unfold jump
  split <;> omega

theorem edge_level (x : Q) (z : Bar K) : edge K x z ∈ level (second K Q) 2 := by
  obtain ⟨w,rfl⟩ := raw_surj K z
  induction w using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => rw [map_neg,map_neg]; exact AddSubgroup.neg_mem _ ih
  | add _ _ ih ik => rw [map_add,map_add]; exact AddSubgroup.add_mem _ ih ik
  | of xs =>
    change edge K x (gen xs) ∈ _
    rw [edge_gen]
    apply map_words _ (shuffle_words xs [x,1])
    intro vs hv
    rw [raw_word]
    exact gen_level (steps_edge _ hv)

theorem edge_grade (x : Q) {n : ℕ} {z : Bar K} (hz : z ∈ grade K n) :
    edge K x z ∈ grade (K × Q) (n+1) := by
  apply map_of_span _ hz
  rintro w ⟨xs,l,rfl⟩
  rw [edge_gen]
  apply map_words _ (shuffle_words xs [x,1])
  intro vs hv
  rw [raw_word]
  have e := hv.length
  simp only [List.length_cons,List.length_nil] at e
  exact gen_grade (by omega)

theorem base_edge (x : Q) {n : ℕ} {z : Bar K} (hz : z ∈ grade K (n+1)) :
    base K Q (edge K x z) = 0 := by
  apply AddSubgroup.mem_bot.mp
  change ((base K Q).comp (edge K x)) z ∈ (⊥ : AddSubgroup _)
  apply map_of_span _ hz
  rintro w ⟨xs,l,rfl⟩
  rw [AddMonoidHom.comp_apply,edge_gen]
  change ((base K Q).comp (raw _)) (shuffle xs [x,1]) ∈ _
  apply map_words _ (shuffle_words xs [x,1])
  intro vs hv
  rw [AddMonoidHom.comp_apply,raw_word,AddSubgroup.mem_bot,base]
  have e := hv.length
  simp only [List.length_cons,List.length_nil] at e
  exact positive_low_projection _ (steps_edge _ hv) (by omega)

theorem base_fiber {n : ℕ} {z : Bar K} (hz : z ∈ grade K (n+1)) :
    base K Q (fiber K Q z) = 0 := by
  apply AddSubgroup.mem_bot.mp
  change ((base K Q).comp (fiber K Q)) z ∈ (⊥ : AddSubgroup _)
  apply map_of_span _ hz
  rintro w ⟨xs,l,rfl⟩
  rw [AddMonoidHom.comp_apply,fiber,base,push_gen,push_gen,List.map_map,AddSubgroup.mem_bot]
  cases xs with
  | nil => simp at l
  | cons a xs =>
    cases xs with
    | nil => simp at l
    | cons b bs => exact gen_degenerate (.repeated (1 : Q) _)

/-- In positive fiber degree this is a genuine cycle modulo the bottom
column in the relative kernel for the compact mark. -/
theorem edge_cycle (C : Chart E K Q) (x : Q) {n : ℕ} {z : Bar K}
    (hz : z ∈ grade K (n+1)) (dz : diff K z = 0) :
    edge K x z ∈ (base K Q).ker ⊓ level (second K Q) 2 ∧
    C.twisted (edge K x z) ∈ (base K Q).ker ⊓ level (second K Q) 1 ∧
    C.twisted (edge K x z) =
      sign _ (n+2) (fiber K Q (push (C.act (C.s x)) z - z)) := by
  have e := C.twisted_edge_boundary x hz
  rw [dz,map_zero,zero_add] at e
  refine ⟨⟨base_edge x hz,edge_level x z⟩,⟨?_,?_⟩,e⟩
  · change base K Q (C.twisted (edge K x z)) = 0
    rw [base_twisted,base_edge _ hz,map_zero]
  · rw [e]
    exact sign_mem _ (fiber_level _)

end Chart

end

end HaefligerThurston.Tail
