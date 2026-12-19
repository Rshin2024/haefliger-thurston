import TailRelative

/-!
# Shuffling a single base edge with a fiber chain

The ordinary signed shuffle descends through right translation.
Only one shuffle summand has a potentially nonconstant final base
edge. Keeping the sign from the boundary gives (-1)^(n+1) when
the fiber simplex is in degree n.
-/

namespace HaefligerThurston.Tail

open Refinement Refinement.Tuples Bar

noncomputable section

variable {E G K Q : Type} [Group E] [Group G] [Group K] [Group Q]

namespace Bar

lemma raw_translate (g : G) (z : Raw G) : raw G (reindex (fun x => x*g) z) = raw G z :=
  proj_invariant g (q G z)

lemma raw_degenerate {z : Raw G} (hz : z ∈ degenerateChains G) : raw G z = 0 := by
  have h : q G z = 0 := (QuotientAddGroup.eq_zero_iff _).mpr (removed_degenerate hz)
  rw [raw,AddMonoidHom.comp_apply,h,map_zero]

/-- The span of the degree-n generators in the direct sum. -/
def grade (G : Type) [Group G] (n : ℕ) : AddSubgroup (Bar G) :=
  AddSubgroup.closure {z | ∃ xs : List G, xs.length = n+1 ∧ z = gen xs}

lemma gen_grade {n : ℕ} {xs : List G} (h : xs.length = n+1) :
    gen xs ∈ grade G n := AddSubgroup.subset_closure ⟨xs,h,rfl⟩

end Bar

namespace Chart

def edge (K : Type) [Group K] (x : Q) : Bar K →+ Bar (K × Q) :=
  lift (fun xs => raw _ (shuffle xs [x,1])) (by simp)
    (fun _ h => raw_degenerate (shuffle_degenerate_left h _)) (by
      intro xs g
      have e : Prod.map (fun y => y*g) (id : Q → Q) =
          (fun v : K × Q => v * (g,1)) := by
        funext v
        exact Prod.ext rfl (mul_one _).symm
      have r := reindex_shuffle (fun y => y*g) (id : Q → Q) xs [x,1]
      rw [e,List.map_id] at r
      rw [← r,raw_translate])

lemma edge_gen (x : Q) (xs : List K) :
    edge K x (gen xs) = raw _ (shuffle xs [x,1]) := lift_gen _ _ _ _ xs

lemma edge_proj (x : Q) (z : Normal K) :
    edge K x (proj K z) = proj _ (pair z (simplex [x,1])) := by
  obtain ⟨w,rfl⟩ := representative z
  induction w using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs =>
    change edge K x (gen xs) = proj _ (pair (simplex xs) (simplex [x,1]))
    rw [edge_gen,pair_simplex]
    rfl
  | neg _ ih => simp only [map_neg,AddMonoidHom.neg_apply,ih]
  | add _ _ ih ik => simp only [map_add,AddMonoidHom.add_apply,ih,ik]

lemma point_proj (x : Q) (z : Normal K) :
    proj _ (pair z (simplex [x])) = proj _ (pair z (simplex [(1 : Q)])) := by
  rw [pair_point,pair_point,← proj_invariant ((1 : K),x) (induced (fun t => (t,(1:Q))) z)]
  change _ = proj _ (induced (fun v : K × Q => v * (1,x)) (induced (fun t => (t,(1:Q))) z))
  rw [induced_comp]
  simp [Function.comp_def]

lemma edge_d_two (x : Q) : d Q (simplex [x,1]) = simplex [1] - simplex [x] := by
  rw [simplex,d_q,boundary_word,faces_cons,faces_cons,faces_nil,map_zero,sub_zero,
    prepend_word,map_sub]
  rfl

/-- A base edge is a cycle in the bar quotient. -/
theorem edge_diff (x : Q) (z : Bar K) : diff _ (edge K x z) = edge K x (diff K z) := by
  suffices e : (diff (K × Q)).comp (edge K x) = (edge K x).comp (diff K) from
    DFunLike.congr_fun e z
  apply ext_gen
  intro xs
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,gen,edge_proj,diff_proj,diff_proj,
    edge_proj,pair_boundary,edge_d_two,map_add,sign_natural,map_sub,map_sub,point_proj x,
    sub_self,map_zero,add_zero]

/-- Shape of the shuffles in which the base step is followed by a
fiber step. The two final base vertices are both the unit. -/
def ended (vs : List (K × Q)) : Prop :=
  ∃ us a b, vs = us ++ [(a,1),(b,1)]

omit [Group K] in
lemma ended_cons (u : K × Q) {vs : List (K × Q)} (h : ended vs) : ended (u :: vs) := by
  obtain ⟨us,a,b,rfl⟩ := h
  exact ⟨u::us,a,b,rfl⟩

omit [Group K] in
lemma ended_point (b a : K) (xs : List K) :
    shuffle (b :: (xs ++ [a])) [(1 : Q)] ∈ words ended := by
  rw [shuffle_point]
  apply word_mem
  induction xs using List.reverseRecOn with
  | nil => exact ⟨[],b,a,rfl⟩
  | append_singleton xs y _ =>
    refine ⟨(b::xs).map (fun t => (t,(1:Q))),y,a,?_⟩
    simp

omit [Group K] in
/-- The distinguished shuffle with the base step last has coefficient
+1 in the signed shuffle. This isolates all the other signs at once. -/
theorem shuffle_except_last (x : Q) (a : K) (xs : List K) :
    shuffle (xs ++ [a]) [x,1] -
      word (((xs ++ [a]).map (fun y => (y,x))) ++ [(a,1)]) ∈ words ended := by
  induction xs with
  | nil =>
    rw [List.nil_append,shuffle_cons,shuffle_nil,shuffle_point]
    simp [terminal]
  | cons b xs ih =>
    rw [List.cons_append,shuffle_cons,terminal_zero_right _ (List.cons_ne_nil _ _),
      add_zero,map_add,List.map_cons,List.cons_append,← prepend_word]
    rw [add_sub_right_comm,← map_sub]
    refine AddSubgroup.add_mem _ (prepend_words (fun _ => ended_cons _) ih) ?_
    exact prepend_words (fun _ => ended_cons _) (sign_mem _ (ended_point b a xs))

variable (C : Chart E K Q)

lemma ended_translate (us : List (K × Q)) (a b : K) :
    ((us ++ [(a,1),(b,1)]).map (fun v => v * (b⁻¹,1))) =
      (us.map (fun v => v * (b⁻¹,1)) ++ [(a * b⁻¹, (1 : Q))]) ++ [1] := by
  have h : (b, (1 : Q)) * (b⁻¹,1) = (1 : K × Q) := by simp
  have e : (a, (1 : Q)) * (b⁻¹,1) = (a * b⁻¹,1) := by simp
  simp only [List.map_append,List.map_cons,List.map_nil,e,h,List.append_assoc]
  rfl

lemma delta_ended {vs : List (K × Q)} (h : ended vs) : C.delta (gen vs) = 0 := by
  obtain ⟨us,a,b,rfl⟩ := h
  have e := gen_translate (us ++ [(a,1),(b,1)]) ((b⁻¹,1) : K × Q)
  rw [ended_translate] at e
  rw [← e]
  apply C.delta_unchanged
  rw [last_snoc]

lemma delta_ended_words {z : Raw (K × Q)} (h : z ∈ words ended) : C.delta (raw _ z) = 0 := by
  apply AddSubgroup.mem_bot.mp
  change (C.delta.comp (raw _)) z ∈ (⊥ : AddSubgroup _)
  apply map_words _ h
  intro vs hv
  rw [AddMonoidHom.comp_apply,raw_word,AddSubgroup.mem_bot]
  exact C.delta_ended hv

/-- Last face of the distinguished shuffle, normalized in E. -/
lemma delta_edge_last (x : Q) (xs : List K) :
    C.delta (edge K x (gen (xs ++ [1]))) =
      sign _ (xs.length + 1)
        (fiber K Q (push (C.act (C.s x)) (gen (xs ++ [1])) - gen (xs ++ [1]))) := by
  have h := C.delta_ended_words (shuffle_except_last x 1 xs)
  rw [map_sub,map_sub,sub_eq_zero,raw_word] at h
  rw [edge_gen,h]
  have pairOne : ((1 : K),(1 : Q)) = (1 : K × Q) := rfl
  have last : ((xs ++ [1]).map (fun t => (t,x))).getLastD (1 : K × Q) = (1,x) := by
    rw [List.map_append,List.map_cons,List.map_nil,last_snoc]
  rw [pairOne,delta_last,List.length_map,List.length_append,List.length_singleton,
    last,List.map_map,fiber,map_sub (push _),push_gen,push_gen,push_gen,List.map_map]
  have e : C.twistedAt (1,x) ∘ (fun y => (y,x)) = MonoidHom.inl K Q ∘ C.act (C.s x) :=
    funext (fun y => C.twisted_edge y x)
  rw [e]
  have v := gen_translate ((xs ++ [1]).map (MonoidHom.inl K Q)) ((1,x) : K × Q)
  rw [List.map_map] at v
  have u : (fun t : K × Q => t * (1,x)) ∘ MonoidHom.inl K Q = (fun a => (a,x)) := by
    funext a
    exact Prod.ext (mul_one a) (one_mul x)
  rw [u] at v
  rw [v]

theorem delta_edge (x : Q) {n : ℕ} {z : Bar K} (hz : z ∈ grade K n) :
    C.delta (edge K x z) = sign _ (n+1) (fiber K Q (push (C.act (C.s x)) z - z)) := by
  induction hz using AddSubgroup.closure_induction with
  | zero => simp
  | neg _ _ ih => simp only [map_neg,ih,map_sub]; abel
  | add _ _ _ _ ih ik => simp only [map_add,ih,ik,map_sub]; abel
  | mem w h =>
    obtain ⟨xs,hx,rfl⟩ := h
    rw [← gen_normalize xs]
    induction xs using List.reverseRecOn with
    | nil => simp
    | append_singleton xs a _ =>
      simp only [normTuple,last_snoc,List.map_append,List.map_cons,List.map_nil,mul_inv_cancel]
      rw [delta_edge_last,List.length_map]
      rw [List.length_append,List.length_singleton] at hx
      rw [hx]

/-- Exact horizontal formula before passing to homology. -/
theorem twisted_edge_boundary (x : Q) {n : ℕ} {z : Bar K} (hz : z ∈ grade K n) :
    C.twisted (edge K x z) =
      edge K x (diff K z) + sign _ (n+1) (fiber K Q (push (C.act (C.s x)) z - z)) := by
  have h := C.delta_edge x hz
  rw [delta,AddMonoidHom.sub_apply,edge_diff] at h
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp h

end Chart

end

end HaefligerThurston.Tail
