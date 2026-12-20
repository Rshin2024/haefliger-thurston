import TailTwist

/-!
# The filtration by nonconstant base transitions

The level with index n allows strictly fewer than n changes. Thus level
zero is the zero subgroup and level one is the column of base degree
zero. This convention avoids a fictitious negative filtration degree.
-/

namespace HaefligerThurston.Tail

open Refinement Refinement.Tuples Bar

noncomputable section

variable {X Y Z W G H K E Q : Type} [Group G] [Group H] [Group K] [Group E] [Group Q]

def jump (x y : Y) : ℕ := by
  classical
  exact if x = y then 0 else 1

@[simp] lemma jump_same (x : Y) : jump x x = 0 := by simp [jump]

lemma jump_ne {x y : Y} (h : x ≠ y) : jump x y = 1 := by simp [jump,h]

lemma jump_triangle (x y z : Y) : jump x z ≤ jump x y + jump y z := by
  classical
  by_cases h : x = y
  · subst y
    simp
  · rw [jump_ne h]
    unfold jump
    split <;> omega

def steps (f : X → Y) : List X → ℕ
  | [] => 0
  | [_] => 0
  | x::y::xs => jump (f x) (f y) + steps f (y::xs)

@[simp] lemma steps_nil (f : X → Y) : steps f [] = 0 := rfl

@[simp] lemma steps_singleton (f : X → Y) (x : X) : steps f [x] = 0 := rfl

lemma steps_cons (f : X → Y) (x y : X) (xs : List X) :
    steps f (x::y::xs) = jump (f x) (f y) + steps f (y::xs) := rfl

lemma steps_face (f : X → Y) {xs us : List X} (h : Face xs us) :
    steps f us ≤ steps f xs ∧ ∀ v, steps f (v::us) ≤ steps f (v::xs) := by
  induction h with
  | drop x xs =>
    cases xs with
    | nil =>
      constructor
      · exact le_rfl
      · intro v
        exact Nat.zero_le _
    | cons y xs =>
      constructor
      · rw [steps_cons]
        omega
      · intro v
        rw [steps_cons,steps_cons f v x,steps_cons f x y]
        have t := jump_triangle (f v) (f x) (f y)
        omega
  | keep x _ ih =>
    refine ⟨ih.2 x,?_⟩
    intro v
    rw [steps_cons,steps_cons f v x]
    exact Nat.add_le_add_left (ih.2 x) _

lemma steps_repeat (f : X → Y) (xs ys : List X) (x : X) :
    steps f (xs ++ x :: x :: ys) = steps f (xs ++ x :: ys) := by
  induction xs with
  | nil => simp [steps_cons]
  | cons y xs ih =>
    cases xs with
    | nil => simp [steps_cons]
    | cons z zs =>
      simp only [List.cons_append,steps_cons f y z] at ih ⊢
      rw [ih]

lemma steps_map_le (f : X → Y) (g : Z → W) (u : X → Z)
    (h : ∀ x y, f x = f y → g (u x) = g (u y)) (xs : List X) :
    steps g (xs.map u) ≤ steps f xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    cases xs with
    | nil => exact le_rfl
    | cons y ys =>
      rw [List.map_cons,List.map_cons,steps_cons,steps_cons f]
      refine Nat.add_le_add ?_ ih
      by_cases e : f x = f y
      · rw [h x y e,jump_same]
        exact Nat.zero_le _
      · rw [jump_ne e]
        unfold jump
        split <;> omega

lemma steps_map_eq (f : X → Y) (g : Z → W) (u : X → Z)
    (h : ∀ x y, f x = f y ↔ g (u x) = g (u y)) (xs : List X) :
    steps g (xs.map u) = steps f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [List.map_cons,List.map_cons,steps_cons,steps_cons f]
      refine congrArg₂ Nat.add ?_ ih
      by_cases e : f x = f y
      · rw [(h x y).mp e,e,jump_same,jump_same]
      · rw [jump_ne e,jump_ne (mt (h x y).mpr e)]

lemma steps_normal (f : G →* H) (xs : List G) :
    steps f (normTuple xs) = steps f xs := by
  apply steps_map_eq
  intro x y
  simp only [map_mul,mul_right_cancel_iff]

lemma steps_snoc (f : X → Y) {xs : List X} (x : X) (h : f (xs.getLastD x) ≠ f x) :
    steps f (xs ++ [x]) = steps f xs + 1 := by
  induction xs with
  | nil => exact (h rfl).elim
  | cons y ys ih =>
    cases ys with
    | nil =>
      change jump (f y) (f x) + 0 = 0 + 1
      rw [jump_ne (show f y ≠ f x from h)]
    | cons z zs =>
      rw [List.getLastD_cons,List.getLastD_cons] at h
      have h' : f ((z :: zs).getLastD x) ≠ f x := by rw [List.getLastD_cons]; exact h
      rw [List.cons_append,List.cons_append,steps_cons,steps_cons f y z,add_assoc,
        ← ih h']
      rfl

lemma steps_zero {f : X → Y} {x : X} {xs : List X} (h : steps f (xs ++ [x]) = 0) :
    ∀ y ∈ xs, f y = f x := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    cases ys with
    | nil =>
      change jump (f y) (f x) + 0 = 0 at h
      have e : f y = f x := by
        by_contra he
        rw [jump_ne he] at h
        omega
      simpa using e
    | cons z zs =>
      rw [List.cons_append,List.cons_append,steps_cons] at h
      have h' : steps f ((z::zs) ++ [x]) = 0 := (Nat.add_eq_zero_iff.mp h).2
      have e : f y = f z := by
        by_contra he
        rw [jump_ne he] at h
        omega
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact e.trans (ih h' z List.mem_cons_self)
      · exact ih h' u hu

namespace Bar

def level (f : G → Y) (n : ℕ) : AddSubgroup (Bar G) :=
  AddSubgroup.closure {z | ∃ xs, steps f xs < n ∧ z = gen xs}

lemma gen_level {f : G → Y} {xs : List G} {n : ℕ} (h : steps f xs < n) :
    gen xs ∈ level f n := AddSubgroup.subset_closure ⟨xs,h,rfl⟩

lemma level_mono (f : G → Y) {n m : ℕ} (h : n ≤ m) : level f n ≤ level f m := by
  apply (AddSubgroup.closure_le _).mpr
  rintro z ⟨xs,hx,rfl⟩
  exact gen_level (lt_of_lt_of_le hx h)

@[simp] theorem level_zero (f : G → Y) : level f 0 = ⊥ := by
  apply le_bot_iff.mp
  apply (AddSubgroup.closure_le _).mpr
  rintro z ⟨xs,hx,rfl⟩
  exact (Nat.not_lt_zero _ hx).elim

theorem diff_level {f : G → Y} {n : ℕ} {z : Bar G} (hz : z ∈ level f n) :
    diff G z ∈ level f n := by
  apply map_of_span _ hz
  rintro w ⟨xs,hx,rfl⟩
  rw [diff_gen]
  apply map_words _ (faces_words xs)
  intro us hu
  rw [raw_word]
  exact gen_level (lt_of_le_of_lt (steps_face f hu).1 hx)

lemma relabel_level {f : G →* H} {g : K → Y} {u : G → K}
    (h : ∀ x y, f x = f y → g (u x) = g (u y))
    {n : ℕ} {z : Bar G} (hz : z ∈ level f n) : relabel u z ∈ level g n := by
  apply map_of_span _ hz
  rintro w ⟨xs,hx,rfl⟩
  rw [relabel_gen]
  exact gen_level (lt_of_le_of_lt (steps_map_le f g u h _) (by rwa [steps_normal]))

end Bar

namespace Chart

variable (C : Chart E K Q)

abbrev second (K Q : Type) [Group K] [Group Q] := MonoidHom.snd K Q

lemma encode_level {n : ℕ} {z : Bar E} (hz : z ∈ level C.p n) :
    C.encode z ∈ level (second K Q) n :=
  relabel_level (fun x y e => (C.snd_coords x).trans (e.trans (C.snd_coords y).symm)) hz

lemma decode_level {n : ℕ} {z : Bar (K × Q)} (hz : z ∈ level (second K Q) n) :
    C.decode z ∈ level C.p n :=
  relabel_level (fun x y e => (C.p_glue x).trans (e.trans (C.p_glue y).symm)) hz

theorem encode_level_iff {n : ℕ} {z : Bar E} :
    C.encode z ∈ level (second K Q) n ↔ z ∈ level C.p n := by
  refine ⟨fun h => ?_,C.encode_level⟩
  simpa only [decode_encode] using C.decode_level h

theorem twisted_level {n : ℕ} {z : Bar (K × Q)} (hz : z ∈ level (second K Q) n) :
    C.twisted z ∈ level (second K Q) n :=
  C.encode_level (diff_level (C.decode_level hz))

lemma steps_twistedAt (xs : List (K × Q)) (w : K × Q) :
    steps (second K Q) (xs.map (C.twistedAt w)) = steps (second K Q) xs := by
  apply steps_map_eq
  intro x y
  change x.2 = y.2 ↔ (C.twistedAt w x).2 = (C.twistedAt w y).2
  rw [twisted_base,twisted_base,mul_right_cancel_iff]

lemma delta_last_lower {n : ℕ} {xs : List (K × Q)}
    (h : steps (second K Q) (xs ++ [1]) < n+1) :
    C.delta (gen (xs ++ [1])) ∈ level (second K Q) n := by
  by_cases e : (xs.getLastD 1).2 = 1
  · rw [delta_unchanged _ e]
    exact AddSubgroup.zero_mem _
  · rw [steps_snoc (second K Q) 1 e] at h
    have hx := Nat.lt_of_succ_lt_succ h
    rw [delta_last]
    apply sign_mem
    exact AddSubgroup.sub_mem _ (gen_level (by rwa [steps_twistedAt])) (gen_level hx)

theorem delta_lower {n : ℕ} {z : Bar (K × Q)} (hz : z ∈ level (second K Q) (n+1)) :
    C.delta z ∈ level (second K Q) n := by
  apply map_of_span _ hz
  rintro w ⟨xs,hx,rfl⟩
  rw [← gen_normalize xs]
  have h : steps (second K Q) (normTuple xs) < n + 1 := by rwa [steps_normal]
  induction xs using List.reverseRecOn with
  | nil => rw [normTuple_nil,gen_nil,map_zero]; exact AddSubgroup.zero_mem _
  | append_singleton xs x _ =>
    simp only [normTuple,last_snoc,List.map_append,List.map_cons,List.map_nil,mul_inv_cancel] at h ⊢
    exact C.delta_last_lower h

end Chart

end

end HaefligerThurston.Tail
