import TailFiltration

/-!
# Simultaneous relative kernels

Use the induced filtration on the actual intersection of chain kernels.
No claim about commutation of associated gradeds with kernels is needed.
-/

namespace HaefligerThurston.Tail

open Refinement Refinement.Tuples Bar

noncomputable section

variable {E K Q E' Q' J : Type} [Group E] [Group K] [Group Q] [Group E'] [Group Q']

namespace Chart

def fiber (K Q : Type) [Group K] [Group Q] : Bar K →+ Bar (K × Q) := push (MonoidHom.inl K Q)

def first (K Q : Type) [Group K] [Group Q] : Bar (K × Q) →+ Bar K := push (MonoidHom.fst K Q)

@[simp] lemma first_fiber (z : Bar K) : first K Q (fiber K Q z) = z := by
  rw [first,fiber,push_comp,MonoidHom.fst_comp_inl]
  exact relabel_id z

lemma fiber_inj (K Q : Type) [Group K] [Group Q] : Function.Injective (fiber K Q) :=
  Function.LeftInverse.injective (g := first K Q) first_fiber

lemma fiber_level (z : Bar K) : fiber K Q z ∈ level (second K Q) 1 := by
  obtain ⟨w,rfl⟩ := raw_surj K z
  induction w using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs =>
    change fiber K Q (gen xs) ∈ _
    rw [fiber,push_gen]
    apply gen_level
    induction xs with
    | nil => exact Nat.zero_lt_succ _
    | cons x xs ih =>
      cases xs with
      | nil => exact Nat.zero_lt_succ _
      | cons y ys =>
        change jump (1 : Q) 1 + steps (second K Q) ((y::ys).map (MonoidHom.inl K Q)) < 1
        rw [jump_same,zero_add]
        exact ih
  | neg _ ih => rw [map_neg,map_neg]; exact AddSubgroup.neg_mem _ ih
  | add _ _ ih ik => rw [map_add,map_add]; exact AddSubgroup.add_mem _ ih ik

theorem retract_level_one {z : Bar (K × Q)} (hz : z ∈ level (second K Q) 1) :
    fiber K Q (first K Q z) = z := by
  change ((fiber K Q).comp (first K Q)) z = AddMonoidHom.id _ z
  apply eq_of_span _ hz
  rintro w ⟨xs,hx,rfl⟩
  have hn : steps (second K Q) (normTuple xs) = 0 := by
    rw [steps_normal]
    omega
  rw [← gen_normalize xs]
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x _ =>
    simp only [normTuple,last_snoc,List.map_append,List.map_cons,List.map_nil,mul_inv_cancel] at hn ⊢
    rw [AddMonoidHom.comp_apply,AddMonoidHom.id_apply,first,fiber,push_gen,push_gen,List.map_map]
    apply congrArg gen
    rw [← List.map_id (xs.map (fun v => v * x⁻¹) ++ [1])] -- compare vertexwise
    rw [List.map_map,Function.comp_id]
    apply List.map_congr_left
    intro v hv
    rcases List.mem_append.mp hv with hv|hv
    · have e : v.2 = 1 := steps_zero hn _ hv
      exact Prod.ext rfl e.symm
    · rw [List.mem_singleton] at hv
      subst v
      rfl

theorem level_one_eq : level (second K Q) 1 = (fiber K Q).range := by
  apply le_antisymm
  · intro z hz
    exact ⟨_,retract_level_one hz⟩
  · rintro z ⟨w,rfl⟩
    exact fiber_level w

variable (C : Chart E K Q)

lemma delta_fiber (z : Bar K) : C.delta (fiber K Q z) = 0 := by
  have h := C.delta_lower (n := 0) (fiber_level z)
  rwa [level_zero,AddSubgroup.mem_bot] at h

lemma twisted_fiber_diff (z : Bar K) : C.twisted (fiber K Q z) = fiber K Q (diff K z) := by
  have e := C.delta_fiber z
  rw [delta,AddMonoidHom.sub_apply,sub_eq_zero] at e
  rw [e,fiber,push_diff]

lemma decode_fiber (z : Bar K) : C.decode (fiber K Q z) = push C.i z := by
  rw [decode,fiber,push,relabel_comp _ (map_one _)]
  have e : C.glue ∘ MonoidHom.inl K Q = C.i := funext C.glue_fiber
  rw [e]
  rfl

namespace Square

variable {C : Chart E K Q} {D : Chart E' K Q'} (F : Square C D)

lemma push_fiber (z : Bar K) :
    push F.prodMap (fiber K Q z) = fiber K Q' z := by
  rw [fiber,push_comp]
  have e : F.prodMap.comp (MonoidHom.inl K Q) = MonoidHom.inl K Q' := by
    apply MonoidHom.ext
    intro a
    exact Prod.ext rfl (map_one F.base)
  rw [e]
  rfl

lemma detect_level_one {z : Bar (K × Q)} (hz : z ∈ level (second K Q) 1)
    (h : push F.prodMap z = 0) : z = 0 := by
  rw [← retract_level_one hz,F.push_fiber] at h
  have e : first K Q z = 0 := fiber_inj K Q' (by rw [h,map_zero])
  rw [← retract_level_one hz,e,map_zero]

end Square

variable {C : Chart E K Q}
  {Es Qs : J → Type} [∀ j, Group (Es j)] [∀ j, Group (Qs j)]
  {D : ∀ j, Chart (Es j) K (Qs j)} (F : ∀ j, Square C (D j))

def original : AddSubgroup (Bar E) :=
  (push C.p).ker ⊓ ⨅ j, (push (F j).top).ker

def relative : AddSubgroup (Bar (K × Q)) :=
  (base K Q).ker ⊓ ⨅ j, (push (F j).prodMap).ker

lemma mem_original {z : Bar E} :
    z ∈ original F ↔ push C.p z = 0 ∧ ∀ j, push (F j).top z = 0 := by
  simp only [original,AddSubgroup.mem_inf,AddSubgroup.mem_iInf,AddMonoidHom.mem_ker]

lemma mem_relative {z : Bar (K × Q)} :
    z ∈ relative F ↔ base K Q z = 0 ∧ ∀ j, push (F j).prodMap z = 0 := by
  simp only [relative,AddSubgroup.mem_inf,AddSubgroup.mem_iInf,AddMonoidHom.mem_ker]

theorem encode_relative_iff {z : Bar E} : C.encode z ∈ relative F ↔ z ∈ original F := by
  rw [mem_original,mem_relative,base_encode]
  constructor
  · rintro ⟨h,hj⟩
    refine ⟨h,fun j => ?_⟩
    have e := hj j
    rw [Square.push_encode] at e
    rw [← (D j).decode_encode (push (F j).top z),e,map_zero]
  · rintro ⟨h,hj⟩
    exact ⟨h,fun j => by rw [Square.push_encode,hj,map_zero]⟩

theorem decode_relative_iff {z : Bar (K × Q)} : C.decode z ∈ original F ↔ z ∈ relative F := by
  rw [← encode_relative_iff,encode_decode]

def filtered (n : ℕ) := relative F ⊓ level (second K Q) n

theorem encode_filtered_iff {n : ℕ} {z : Bar E} :
    C.encode z ∈ filtered F n ↔ z ∈ original F ⊓ level C.p n := by
  rw [filtered,AddSubgroup.mem_inf,AddSubgroup.mem_inf,encode_relative_iff,encode_level_iff]

theorem filtered_diff {n : ℕ} {z : Bar (K × Q)} (hz : z ∈ filtered F n) :
    diff _ z ∈ filtered F n := by
  obtain ⟨h,hj⟩ := (mem_relative F).mp hz.1
  refine ⟨(mem_relative F).mpr ⟨?_, fun j => ?_⟩,diff_level hz.2⟩
  · change push (second K Q) z = 0 at h
    rw [base,push_diff,h,map_zero]
  · rw [push_diff,hj,map_zero]

theorem filtered_twisted {n : ℕ} {z : Bar (K × Q)} (hz : z ∈ filtered F n) :
    C.twisted z ∈ filtered F n := by
  obtain ⟨h,hj⟩ := (mem_relative F).mp hz.1
  refine ⟨(mem_relative F).mpr ⟨?_,fun j => ?_⟩,C.twisted_level hz.2⟩
  · rw [base_twisted,h,map_zero]
  · rw [Square.push_twisted,hj,map_zero]

/-- Equality of the two induced differentials on every graded layer of
the actual intersection of kernels. -/
theorem relative_lower {n : ℕ} {z : Bar (K × Q)} (hz : z ∈ filtered F (n+1)) :
    C.twisted z - diff _ z ∈ filtered F n :=
  ⟨(relative F).sub_mem (filtered_twisted F hz).1 (filtered_diff F hz).1,C.delta_lower hz.2⟩

/-- With even one sheet restriction, the whole bottom filtration level
of this relative complex is zero, already before taking homology. -/
theorem selected_bottom (j : J) : filtered F 1 = ⊥ := by
  apply le_bot_iff.mp
  intro z hz
  exact AddSubgroup.mem_bot.mpr ((F j).detect_level_one hz.2 (((mem_relative F).mp hz.1).2 j))

end Chart

end

end HaefligerThurston.Tail
