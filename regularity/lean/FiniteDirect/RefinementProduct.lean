import FiniteDirect.RefinementShuffle

/-!
# Descent of the shuffle and the Leibniz rule

Degenerate tuples are killed on both sides. The resulting product
on the normalized chains of E G is shuffle followed by vertexwise
multiplication, and multiplication by a zero-simplex is literal
constant right translation.
-/

namespace FiniteOrderTools.Refinement.Tuples

variable {X Y G : Type}

lemma Degenerate.ne_nil {xs : List X} (h : Degenerate xs) : xs ≠ [] := by
  cases h <;> simp

lemma terminal_zero_left {xs : List X} (h : xs ≠ []) (ys : List Y) :
    (terminal xs ys : Raw (X × Y)) = 0 := by
  cases xs <;> cases ys <;> simp_all [terminal]

lemma terminal_zero_right (xs : List X) {ys : List Y} (h : ys ≠ []) :
    (terminal xs ys : Raw (X × Y)) = 0 := by
  cases xs <;> cases ys <;> simp_all [terminal]

theorem shuffle_degenerate_left {xs : List X} (h : Degenerate xs) (ys : List Y) :
    shuffle xs ys ∈ degenerateChains (X × Y) := by
  induction h generalizing ys with
  | repeated x xs =>
    induction ys with
    | nil => simp
    | cons y ys ih =>
      rw [shuffle_cons,terminal_zero_left (List.cons_ne_nil _ _),add_zero,map_add]
      apply AddSubgroup.add_mem
      · rw [shuffle_cons]
        exact prepend_twice _ _
      · exact prepend_degenerate _ (sign_mem _ ih)
  | extend x h ih =>
    induction ys with
    | nil => simp
    | cons y ys ih' =>
      rw [shuffle_cons, terminal_zero_left h.ne_nil, add_zero]
      exact prepend_degenerate _ (AddSubgroup.add_mem _ (ih _) (sign_mem _ ih'))

theorem shuffle_degenerate_right (xs : List X) {ys : List Y} (h : Degenerate ys) :
    shuffle xs ys ∈ degenerateChains (X × Y) := by
  induction h generalizing xs with
  | repeated y ys =>
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [shuffle_cons,terminal_zero_right _ (List.cons_ne_nil _ _),add_zero,map_add]
      apply AddSubgroup.add_mem _ (prepend_degenerate _ ih)
      rw [sign_natural,shuffle_cons x xs y ys]
      exact sign_mem _ (prepend_twice _ _)
  | extend y h ih =>
    induction xs with
    | nil => simp
    | cons x xs ih' =>
      rw [shuffle_cons,terminal_zero_right _ h.ne_nil,add_zero]
      exact prepend_degenerate _ (AddSubgroup.add_mem _ ih' (sign_mem _ (ih _)))

lemma left_removed (ys : List Y) {z : Raw X} (h : z ∈ removed X) :
    left ys z ∈ removed (X × Y) := by
  apply map_of_span _ h
  rintro w (rfl|hw)
  · simp
  · apply removed_degenerate
    apply map_of_span _ hw
    rintro v ⟨xs,hx,rfl⟩
    rw [left_word]
    exact shuffle_degenerate_left hx ys

lemma right_removed (xs : List X) {z : Raw Y} (h : z ∈ removed Y) :
    rightFactor xs z ∈ removed (X × Y) := by
  apply map_of_span _ h
  rintro w (rfl|hw)
  · simp
  · apply removed_degenerate
    apply map_of_span _ hw
    rintro v ⟨ys,hy,rfl⟩
    rw [rightFactor_word]
    exact shuffle_degenerate_right xs hy

def rawPair : Raw X →+ Raw Y →+ Raw (X × Y) := FreeAbelianGroup.lift rightFactor

lemma rawPair_word (xs : List X) (z : Raw Y) :
    rawPair (word xs) z = rightFactor xs z := by
  rw [rawPair, word, FreeAbelianGroup.lift_apply_of]

lemma rawPair_word' (z : Raw X) (ys : List Y) :
    rawPair z (word ys) = left ys z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs =>
    change rawPair (word xs) (word ys) = left ys (word xs)
    rw [rawPair_word,rightFactor_word,left_word]
  | neg _ ih => rw [map_neg,AddMonoidHom.neg_apply,ih,map_neg]
  | add _ _ ih ik => rw [map_add,AddMonoidHom.add_apply,ih,ik,map_add]

lemma rawPair_removed_left {z : Raw X} (h : z ∈ removed X) (w : Raw Y) :
    rawPair z w ∈ removed (X × Y) := by
  induction w using FreeAbelianGroup.induction_on with
  | zero => simp
  | of ys =>
    change rawPair z (word ys) ∈ _
    rw [rawPair_word']
    exact left_removed _ h
  | neg _ ih => rw [map_neg]; exact AddSubgroup.neg_mem _ ih
  | add _ _ ih ik => rw [map_add]; exact AddSubgroup.add_mem _ ih ik

lemma rawPair_removed_right (z : Raw X) {w : Raw Y} (h : w ∈ removed Y) :
    rawPair z w ∈ removed (X × Y) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs =>
    change rawPair (word xs) w ∈ _
    rw [rawPair_word]
    exact right_removed _ h
  | neg _ ih => rw [map_neg,AddMonoidHom.neg_apply]; exact AddSubgroup.neg_mem _ ih
  | add _ _ ih ik => rw [map_add,AddMonoidHom.add_apply]; exact AddSubgroup.add_mem _ ih ik

def pairRight (z : Raw X) : Normal Y →+ Normal (X × Y) :=
  QuotientAddGroup.map (removed Y) (removed _) (rawPair z)
    (fun _ h => rawPair_removed_right _ h)

lemma pairRight_q (z : Raw X) (w : Raw Y) : pairRight z (q Y w) = q _ (rawPair z w) := rfl

def pairRightHom : Raw X →+ Normal Y →+ Normal (X × Y) where
  toFun := pairRight
  map_zero' := by
    apply AddMonoidHom.ext
    intro z
    obtain ⟨w,rfl⟩ := representative z
    rw [pairRight_q]
    simp
  map_add' u v := by
    apply AddMonoidHom.ext
    intro z
    obtain ⟨w,rfl⟩ := representative z
    rw [AddMonoidHom.add_apply,pairRight_q,pairRight_q,pairRight_q,map_add,
      AddMonoidHom.add_apply,map_add]

def pair : Normal X →+ Normal Y →+ Normal (X × Y) :=
  QuotientAddGroup.lift (removed X) pairRightHom (by
    intro z hz
    apply AddMonoidHom.mem_ker.mpr
    apply AddMonoidHom.ext
    intro w
    obtain ⟨t,rfl⟩ := representative w
    change q _ (rawPair z t) = 0
    exact (QuotientAddGroup.eq_zero_iff _).mpr (rawPair_removed_left hz _))

lemma pair_q (z : Raw X) (w : Raw Y) : pair (q X z) (q Y w) = q _ (rawPair z w) := rfl

lemma pair_simplex (xs : List X) (ys : List Y) :
    pair (simplex xs) (simplex ys) = q _ (shuffle xs ys) := by
  rw [simplex,simplex,pair_q,rawPair_word,rightFactor_word]

lemma exceptional_zero (xs : List X) (ys : List Y) :
    q (X × Y) (exceptional xs ys) = 0 := by
  cases xs with
  | nil => exact map_zero _
  | cons x xs =>
    cases ys with
    | nil => exact map_zero _
    | cons y ys =>
      rw [exceptional]
      cases xs <;> cases ys <;> first | exact simplex_nil | exact map_zero _

theorem pair_boundary (xs : List X) (ys : List Y) :
    d _ (pair (simplex xs) (simplex ys)) =
      pair (d _ (simplex xs)) (simplex ys) +
        sign _ (xs.length-1) (pair (simplex xs) (d _ (simplex ys))) := by
  rw [pair_simplex, d_q, shuffle_boundary, map_add, exceptional_zero, add_zero, map_add,
    sign_natural, simplex, simplex, d_q, d_q, pair_q, pair_q, rawPair_word, rawPair_word',
    boundary_word, boundary_word]

lemma pair_boundary_right (xs : List X) (z : Normal Y) :
    d _ (pair (simplex xs) z) =
      pair (d _ (simplex xs)) z +
        sign _ (xs.length-1) (pair (simplex xs) (d _ z)) := by
  obtain ⟨t,rfl⟩ := representative z
  induction t using FreeAbelianGroup.induction_on with
  | zero => simp
  | of ys => exact pair_boundary xs ys
  | neg _ ih => simp only [map_neg,ih]; abel
  | add _ _ ih ik => simp only [map_add,ih,ik]; abel

theorem pair_leibniz {S : Set X} {n : ℕ} {u : Normal X} (h : u ∈ supported S n)
    (v : Normal Y) : d _ (pair u v) =
      pair (d _ u) v + sign _ n (pair u (d _ v)) := by
  induction h using AddSubgroup.closure_induction with
  | mem u h =>
    obtain ⟨xs,l,_,rfl⟩ := h
    rw [pair_boundary_right,l,Nat.add_sub_cancel]
  | zero => simp
  | neg _ _ ih => simp only [map_neg,AddMonoidHom.neg_apply,ih]; abel
  | add _ _ _ _ ih ik => simp only [map_add,AddMonoidHom.add_apply,ih,ik]; abel

/-- Product on the normalized chains of the simplicial group E G. -/
def product [Mul G] (u v : Normal G) : Normal G :=
  induced (fun p : G × G => p.1 * p.2) (pair u v)

theorem product_leibniz [Mul G] {S : Set G} {n : ℕ} {u : Normal G}
    (h : u ∈ supported S n) (v : Normal G) :
    d _ (product u v) = product (d _ u) v + sign _ n (product u (d _ v)) := by
  unfold product
  rw [induced_chain,pair_leibniz h,map_add,sign_natural]

lemma shuffle_point (x : X) (xs : List X) (y : Y) :
    shuffle (x::xs) [y] = word ((x::xs).map (fun t => (t,y))) := by
  induction xs generalizing x with
  | nil => rw [shuffle_cons]; simp [terminal]
  | cons z zs ih =>
    rw [shuffle_cons,terminal_zero_left (List.cons_ne_nil _ _),ih,shuffle_nil',map_zero,
      add_zero,add_zero,prepend_word,List.map_cons]
    rfl

lemma pair_point (u : Normal X) (y : Y) :
    pair u (simplex [y]) = induced (fun t => (t,y)) u := by
  obtain ⟨t,rfl⟩ := representative u
  induction t using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs =>
    change pair (simplex xs) (simplex [y]) = induced (fun t => (t,y)) (simplex xs)
    cases xs with
    | nil => simp
    | cons x xs => rw [pair_simplex,shuffle_point,induced_simplex]; rfl
  | neg _ ih => rw [map_neg,map_neg,AddMonoidHom.neg_apply,ih,map_neg]
  | add _ _ ih ik => rw [map_add,map_add,AddMonoidHom.add_apply,ih,ik,map_add]

theorem product_right [Monoid G] (u : Normal G) (g : G) :
    product u (simplex [g]) = (translations G).op g u := by
  rw [product,pair_point,induced_comp]
  rfl

end FiniteOrderTools.Refinement.Tuples
