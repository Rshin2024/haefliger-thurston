import TailAWBar

/-!
# Signed cross product on the two bar quotients
-/

namespace HaefligerThurston.Tail.Bar

open Refinement Refinement.Tuples

variable {K Q L R : Type} [Group K] [Group Q] [Group L] [Group R]

lemma shuffle_translate (a : K) (b : Q) (xs : List K) (ys : List Q) :
    raw _ (shuffle (xs.map (fun t => t*a)) (ys.map (fun t => t*b))) =
      raw _ (shuffle xs ys) := by
  rw [← reindex_shuffle]
  exact raw_translate (a,b) _

def crossRight (Q : Type) [Group Q] (xs : List K) : Bar Q →+ Bar (K × Q) :=
  lift (fun ys => raw _ (shuffle xs ys)) (by simp)
    (fun _ h => raw_degenerate (shuffle_degenerate_right _ h))
    (fun ys b => by simpa using shuffle_translate 1 b xs ys)

lemma crossRight_gen (xs : List K) (ys : List Q) :
    crossRight Q xs (gen ys) = raw _ (shuffle xs ys) := lift_gen _ _ _ _ _

def cross : Bar K →+ Bar Q →+ Bar (K × Q) :=
  lift (crossRight Q) (by
      apply ext_gen
      intro ys
      rw [crossRight_gen,shuffle_nil,map_zero,AddMonoidHom.zero_apply])
    (fun xs h => by
      apply ext_gen
      intro ys
      rw [crossRight_gen,raw_degenerate (shuffle_degenerate_left h ys),AddMonoidHom.zero_apply])
    (fun xs a => by
      apply ext_gen
      intro ys
      rw [crossRight_gen,crossRight_gen]
      simpa using shuffle_translate a 1 xs ys)

lemma cross_gen (xs : List K) (ys : List Q) : cross (gen xs) (gen ys) = raw _ (shuffle xs ys) := by
  rw [cross,lift_gen,crossRight_gen]

lemma cross_proj (u : Normal K) (v : Normal Q) :
    cross (proj _ u) (proj _ v) = proj _ (pair u v) := by
  obtain ⟨a,rfl⟩ := representative u
  obtain ⟨b,rfl⟩ := representative v
  induction a using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,AddMonoidHom.neg_apply,ih]
  | add _ _ ih ik => simp only [map_add,AddMonoidHom.add_apply,ih,ik]
  | of xs =>
    induction b using FreeAbelianGroup.induction_on with
    | zero => simp
    | neg _ ih => simp only [map_neg,ih]
    | add _ _ ih ik => simp only [map_add,ih,ik]
    | of ys =>
      change cross (gen xs) (gen ys) = proj _ (pair (simplex xs) (simplex ys))
      rw [cross_gen,pair_simplex]
      rfl

lemma cross_diff {n : ℕ} {u : Bar K} (hu : u ∈ grade K n) (v : Bar Q) :
    diff _ (cross u v) = cross (diff K u) v + sign _ n (cross u (diff Q v)) := by
  induction hu using AddSubgroup.closure_induction with
  | zero => simp
  | neg _ _ ih => simp only [map_neg,AddMonoidHom.neg_apply,ih]; abel
  | add _ _ _ _ ih ik => simp only [map_add,AddMonoidHom.add_apply,ih,ik]; abel
  | mem w h =>
    obtain ⟨xs,l,rfl⟩ := h
    obtain ⟨z,rfl⟩ := proj_surj _ v
    rw [gen,cross_proj,diff_proj,diff_proj,diff_proj,cross_proj,cross_proj,
      pair_boundary_right,l,Nat.add_sub_cancel,map_add,sign_natural]

lemma cross_natural (f : K →* L) (g : Q →* R) (u : Bar K) (v : Bar Q) :
    push (f.prodMap g) (cross u v) = cross (push f u) (push g v) := by
  obtain ⟨a,rfl⟩ := raw_surj _ u
  obtain ⟨b,rfl⟩ := raw_surj _ v
  induction a using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,AddMonoidHom.neg_apply,ih]
  | add _ _ ih ik => simp only [map_add,AddMonoidHom.add_apply,ih,ik]
  | of xs =>
    induction b using FreeAbelianGroup.induction_on with
    | zero => simp
    | neg _ ih => simp only [map_neg,ih]
    | add _ _ ih ik => simp only [map_add,ih,ik]
    | of ys =>
      change push _ (cross (gen xs) (gen ys)) = cross (push _ (gen xs)) (push _ (gen ys))
      rw [push_gen,push_gen,cross_gen,cross_gen,push_raw]
      exact congrArg (raw _) (reindex_shuffle f g xs ys)

lemma cross_level (u : Bar K) {ys : List Q} {n : ℕ} (h : steps id ys < n) :
    cross u (gen ys) ∈ level (Chart.second K Q) n := by
  obtain ⟨a,rfl⟩ := raw_surj _ u
  induction a using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih =>
    rw [map_neg,map_neg,AddMonoidHom.neg_apply]
    exact AddSubgroup.neg_mem _ ih
  | add _ _ ih ik =>
    rw [map_add,map_add,AddMonoidHom.add_apply]
    exact AddSubgroup.add_mem _ ih ik
  | of xs =>
    change cross (gen xs) (gen ys) ∈ _
    rw [cross_gen]
    apply map_words _ (shuffle_words _ _)
    intro ts ht
    rw [raw_word]
    exact gen_level (lt_of_eq_of_lt (steps_shuffle id ht) h)

lemma cross_grade {u : Bar K} {m : ℕ} (hu : u ∈ grade K m) {ys : List Q} {n : ℕ}
    (h : ys.length = n+1) : cross u (gen ys) ∈ grade _ (m+n) := by
  induction hu using AddSubgroup.closure_induction with
  | zero => simp
  | neg _ _ ih =>
    rw [map_neg,AddMonoidHom.neg_apply]
    exact AddSubgroup.neg_mem _ ih
  | add _ _ _ _ ih ik =>
    rw [map_add,AddMonoidHom.add_apply]
    exact AddSubgroup.add_mem _ ih ik
  | mem w hw =>
    obtain ⟨xs,l,rfl⟩ := hw
    rw [cross_gen]
    apply map_words _ (shuffle_words _ _)
    intro ts ht
    rw [raw_word]
    have e := ht.length
    exact gen_grade (by omega)

lemma cross_base {u : Bar K} {m : ℕ} (hu : u ∈ grade K (m+1)) (ys : List Q) :
    Chart.base K Q (cross u (gen ys)) = 0 := by
  induction hu using AddSubgroup.closure_induction with
  | zero => simp
  | neg _ _ ih => simp only [map_neg,AddMonoidHom.neg_apply,ih,neg_zero]
  | add _ _ _ _ ih ik => simp only [map_add,AddMonoidHom.add_apply,ih,ik,add_zero]
  | mem w hw =>
    obtain ⟨xs,l,rfl⟩ := hw
    rw [cross_gen]
    apply AddSubgroup.mem_bot.mp
    change ((Chart.base K Q).comp (raw _)) (shuffle xs ys) ∈ _
    apply map_words _ (shuffle_words _ _)
    intro ts ht
    rw [AddMonoidHom.comp_apply,raw_word,AddSubgroup.mem_bot,Chart.base]
    have e := ht.length
    apply positive_low_projection _ (m := ys.length)
    · have p : 0 < ys.length := by cases ht <;> simp
      have t := steps_bound id ys
      have s : steps (MonoidHom.snd K Q) ts = steps id ys := steps_shuffle id ht
      omega
    · omega

lemma cross_fiber (u : Bar K) (y : Q) : cross u (gen [y]) = Chart.fiber K Q u := by
  obtain ⟨a,rfl⟩ := proj_surj _ u
  rw [gen,cross_proj,Chart.point_proj y,pair_point,Chart.fiber,push_proj]
  rfl

lemma cross_edge (u : Bar K) (y z : Q) : cross u (gen [y,z]) = Chart.edge K (y * z⁻¹) u := by
  have e := gen_translate [y,z] z⁻¹
  rw [List.map_cons,List.map_cons,List.map_nil,mul_inv_cancel] at e
  obtain ⟨a,rfl⟩ := proj_surj _ u
  rw [← e,gen,cross_proj,Chart.edge_proj]

omit [Group K] [Group Q] in
lemma shuffle_left_point (x : K) (y : Q) (ys : List Q) :
    shuffle [x] (y::ys) = word ((y::ys).map (fun a => (x,a))) := by
  induction ys generalizing y with
  | nil => rw [shuffle_cons]; simp [terminal]
  | cons z zs ih =>
    rw [shuffle_cons,terminal_zero_right _ (List.cons_ne_nil _ _),ih,shuffle_nil,
      List.length_nil,sign_zero,zero_add,add_zero,prepend_word]
    rfl

lemma cross_left_unit (ys : List Q) :
    cross (gen [(1 : K)]) (gen ys) = push (MonoidHom.inr K Q) (gen ys) := by
  cases ys with
  | nil => rw [gen_nil,map_zero,map_zero]
  | cons y ys => rw [cross_gen,shuffle_left_point,raw_word,push_gen]; rfl

end HaefligerThurston.Tail.Bar
