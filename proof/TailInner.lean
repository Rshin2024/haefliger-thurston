import TailSupport

/-!
# Inner invariance and the finite cutoff condition

The cutoff hypothesis is an algebraic equality of conjugates on finite
lists of group elements. No homological assumption on the action is made.
We construct a homogeneous filling, also tracking the relative column.
-/

namespace HaefligerThurston.Tail

open Refinement Refinement.Tuples Bar

noncomputable section

variable {X Y E G H K Q : Type} [Group E] [Group G] [Group H] [Group K] [Group Q]

lemma prism_words_length (f g : X → Y) (xs : List X) :
    prismWords f g xs ∈ words (fun ys => ys.length = xs.length + 1) := by
  induction xs with
  | nil => simp [prismWords]
  | cons x xs ih =>
    rw [prismWords]
    apply prepend_words (P := fun ys => ys.length = xs.length+1)
    · intro ys h
      rw [List.length_cons,h,List.length_cons]
    · exact AddSubgroup.sub_mem _ (word_mem (by rw [List.length_map,List.length_cons])) ih

lemma prism_words_commute {f g u : X → X} (h : u ∘ f = f ∘ u) (k : u ∘ g = g ∘ u)
    (xs : List X) : reindex u (prismWords f g xs) = prismWords f g (xs.map u) := by
  induction xs with
  | nil => simp [prismWords]
  | cons x xs ih =>
    have e : u (f x) = f (u x) := congrFun h x
    rw [List.map_cons,prismWords,prismWords,reindex_prepend,map_sub,reindex_word,ih,e]
    rw [← List.map_cons,List.map_map,List.map_map,k]

lemma prism_commute {f g u : X → X} (h : u ∘ f = f ∘ u) (k : u ∘ g = g ∘ u)
    (z : Normal X) : induced u (prism f g z) = prism f g (induced u z) := by
  obtain ⟨w,rfl⟩ := representative z
  rw [prism_q,induced_q,induced_q,prism_q]
  induction w using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs =>
    change q _ (reindex u (prismRaw f g (word xs))) =
      q _ (prismRaw f g (reindex u (word xs)))
    rw [prism_word,reindex_word,prism_word,prism_words_commute h k]
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]

namespace Bar

/-- On right coinvariants left multiplication induces conjugation. -/
lemma left_proj (a : G) (z : Normal G) :
    proj G (induced (fun x => a*x) z) = push (MulAut.conj a).toMonoidHom (proj G z) := by
  rw [push_proj,← proj_invariant a⁻¹ (induced (fun x => a*x) z)]
  change proj G (induced (fun x => x*a⁻¹) (induced (fun x => a*x) z)) = _
  rw [induced_comp]
  rfl

def innerPrism (a : G) : Bar G →+ Bar G :=
  descend ((proj G).comp (prism id (fun x => a*x))) (by
    intro g z
    have h : (fun x : G => x*g) ∘ (fun x => a*x) = (fun x => a*x) ∘ (fun x => x*g) :=
      funext (fun x => mul_assoc a x g)
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply]
    change proj G (prism id (fun x => a*x) (induced (fun x => x*g) z)) = _
    rw [← prism_commute (f := id) (u := fun x : G => x*g) rfl h]
    exact proj_invariant g _)

lemma innerPrism_proj (a : G) (z : Normal G) :
    innerPrism a (proj G z) = proj G (prism id (fun x => a*x) z) := rfl

theorem innerPrism_grade (a : G) {n : ℕ} {z : Bar G} (hz : z ∈ grade G n) :
    innerPrism a z ∈ grade G (n+1) := by
  apply map_of_span _ hz
  rintro w ⟨xs,l,rfl⟩
  rw [gen,innerPrism_proj,simplex,prism_q,prism_word]
  change raw G (prismWords id (fun x => a*x) xs) ∈ _
  apply map_words _ (prism_words_length _ _ xs)
  intro ys hy
  rw [raw_word]
  exact gen_grade (by rw [hy,l])

theorem inner_homotopy (a : G) (z : Bar G) :
    diff G (innerPrism a z) + innerPrism a (diff G z) =
      push (MulAut.conj a).toMonoidHom z - z := by
  obtain ⟨w,rfl⟩ := proj_surj G z
  rw [innerPrism_proj,diff_proj,diff_proj,innerPrism_proj,← map_add,prism_homotopy,
    map_sub,induced_id,left_proj]

/-- A chain only tests a homomorphism on finitely many elements. -/
theorem finite_test (H : Type) [Group H] (z : Bar G) :
    ∃ xs : List G, ∀ f g : G →* H, (∀ a ∈ xs, f a = g a) → push f z = push g z := by
  obtain ⟨w,rfl⟩ := raw_surj G z
  induction w using FreeAbelianGroup.induction_on with
  | zero => exact ⟨[],fun _ _ _ => by simp⟩
  | of xs =>
    refine ⟨xs,fun f g h => ?_⟩
    change push f (gen xs) = push g (gen xs)
    rw [push_gen,push_gen,List.map_congr_left h]
  | neg _ ih =>
    obtain ⟨xs,hx⟩ := ih
    exact ⟨xs,fun f g h => by rw [map_neg,map_neg,map_neg,hx f g h]⟩
  | add _ _ ih ik =>
    obtain ⟨xs,hx⟩ := ih
    obtain ⟨ys,hy⟩ := ik
    refine ⟨xs ++ ys,fun f g h => ?_⟩
    rw [map_add,map_add,map_add,hx f g (fun u hu => h u (List.mem_append_left _ hu)),
      hy f g (fun u hu => h u (List.mem_append_right _ hu))]

end Bar

namespace Chart

variable (C : Chart E K Q)

/-- The precise finite-support input needed from the geometric cutoff. -/
def Cutoff : Prop :=
  ∀ g : E, ∀ xs : List K, ∃ k : K, ∀ a ∈ xs, g * C.i a * g⁻¹ = C.i (k * a * k⁻¹)

/-- No need to choose one cutoff simultaneously for infinitely many
cycles, nor to make the cutoff depend additively on a cycle. -/
theorem cutoff_on_chain (h : C.Cutoff) (g : E) (z : Bar K) :
    ∃ k : K, push (C.act g) z = push (MulAut.conj k).toMonoidHom z := by
  obtain ⟨xs,hx⟩ := finite_test K z
  obtain ⟨k,hk⟩ := h g xs
  refine ⟨k,hx _ _ (fun a ha => C.inj ?_)⟩
  rw [i_act,hk a ha]
  rfl

theorem cutoff_trivial (h : C.Cutoff) (g : E) {n : ℕ} {z : Bar K}
    (hz : z ∈ grade K n) (dz : diff K z = 0) :
    ∃ w ∈ grade K (n+1), diff K w = push (C.act g) z - z := by
  obtain ⟨k,hk⟩ := C.cutoff_on_chain h g z
  refine ⟨innerPrism k z,innerPrism_grade k hz,?_⟩
  have e := inner_homotopy k z
  rwa [dz,map_zero,add_zero,← hk] at e

/-- Even in the absence of cutoff, the homology action is independent
of the chosen lift of a base element. -/
theorem lift_independent {g g' : E} (e : C.p g = C.p g') {n : ℕ} {z : Bar K}
    (hz : z ∈ grade K n) (dz : diff K z = 0) :
    ∃ w ∈ grade K (n+1), diff K w = push (C.act g) z - push (C.act g') z := by
  have m : C.p (g * g'⁻¹) = 1 := by rw [map_mul,map_inv,e,mul_inv_cancel]
  obtain ⟨k,hk⟩ := (C.exactness _).mp m
  have a : (MulAut.conj k).toMonoidHom.comp (C.act g') = C.act g := by
    apply MonoidHom.ext
    intro y
    change k * C.act g' y * k⁻¹ = C.act g y
    rw [← C.act_inner,← C.act_mul,hk,inv_mul_cancel_right]
  refine ⟨innerPrism k (push (C.act g') z),innerPrism_grade k (push_grade _ hz),?_⟩
  have t := inner_homotopy k (push (C.act g') z)
  rwa [← push_diff,dz,map_zero,map_zero,add_zero,push_comp,a] at t

/-- Every proposed incoming degree-one edge differential is a boundary
inside the bottom filtered relative complex, with a primitive in the
correct degree. -/
theorem edge_trivial (h : C.Cutoff) (x : Q) {n : ℕ} {z : Bar K}
    (hz : z ∈ grade K (n+1)) (dz : diff K z = 0) :
    ∃ w ∈ grade (K × Q) (n+2),
      w ∈ (base K Q).ker ⊓ level (second K Q) 1 ∧
      C.twisted w = C.twisted (edge K x z) := by
  obtain ⟨u,hu,du⟩ := C.cutoff_trivial h (C.s x) hz dz
  refine ⟨sign _ (n+2) (fiber K Q u), sign_mem _ (push_grade (MonoidHom.inl K Q) hu),
    sign_mem _ (show fiber K Q u ∈ (base K Q).ker ⊓ level (second K Q) 1 from
      ⟨base_fiber hu,fiber_level u⟩),?_⟩
  rw [sign_natural,twisted_fiber_diff,du,(C.edge_cycle x hz dz).2.2]

end Chart

end

end HaefligerThurston.Tail
