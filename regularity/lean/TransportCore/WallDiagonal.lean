import TransportCore.WallColumns

/-! Coordinatewise operators and the right action on a free column. -/
noncomputable section
namespace FiniteOrderTools.Wall
open Finsupp
variable {A : Type} [Ring A] {I : Type}


open FiniteOrderTools.Refinement
variable {R : Type} [Ring R] {D : DGA A} {C : DGA R}
    {L : Shape D} {M : Shape C} {h : I → ℕ} {n r : ℕ} {z : I →₀ A}

def diag (f : I → A →+ R) : (I →₀ A) →+ (I →₀ R) :=
  liftAddHom fun i => (singleAddHom i).comp (f i)

lemma diag_single (f : I → A →+ R) (i : I) (a : A) :
    diag f (single i a) = single i (f i a) :=
  liftAddHom_apply_single _ _ _

lemma diag_coeff (f : I → A →+ R) (v : I →₀ A) (i : I) :
    diag f v i = f i (v i) := by
  induction v using Finsupp.induction with
  | zero => simp
  | single_add j a _ _ _ ih =>
    rw [map_add,diag_single,add_apply,add_apply,map_add,ih]
    by_cases e : i=j
    · subst i;rw [single_eq_same,single_eq_same]
    · rw [single_eq_of_ne e,single_eq_of_ne e,map_zero]

lemma diag_low (f : I → A →+ R) (a : z ∈ low A h r) : diag f z ∈ low R h r := by
  rw [low_iff] at *
  intro i hi
  rw [mem_support_iff,diag_coeff] at hi
  exact a i (mem_support_iff.mpr (fun e => hi (by rw [e,map_zero])))

lemma diag_graded {f : I → A →+ R}
    (u : ∀ i j x, x ∈ L.grade j → f i x ∈ M.grade j)
    (a : z ∈ graded L h n) : diag f z ∈ graded M h n := by
  intro i
  rw [diag_coeff]
  have e := piece_value a i
  rw [part] at e ⊢
  split
  · rename_i v
    rw [ite_eq_left v] at e
    exact u i _ _ e
  · rename_i v
    rw [ite_eq_right v,AddSubgroup.mem_bot] at e
    rw [e,map_zero]
    exact AddSubgroup.zero_mem _

def act (x : A) : (I →₀ A) →+ (I →₀ A) :=
  diag fun _ => AddMonoidHom.mulRight x

lemma act_coeff (x : A) (v : I →₀ A) (i : I) : act x v i = v i*x :=
  diag_coeff _ _ _

lemma act_single (x : A) (i : I) (a : A) : act x (single i a) = single i (a*x) :=
  diag_single _ _ _

@[simp] lemma act_one (v : I →₀ A) : act 1 v = v := by ext;rw [act_coeff,mul_one]
@[simp] lemma act_zero (v : I →₀ A) : act 0 v = 0 := by ext;rw [act_coeff,mul_zero,zero_apply]

lemma acted (x y : A) (v : I →₀ A) : act y (act x v) = act (x*y) v := by
  ext
  rw [act_coeff,act_coeff,act_coeff,mul_assoc]

def actBy (a : I →₀ A) : A →+ (I →₀ A) where
  toFun x := act x a
  map_zero' := act_zero _
  map_add' x y := by ext;rw [add_apply,act_coeff,act_coeff,act_coeff,mul_add]

lemma actBy_val (a : I →₀ A) (x : A) : actBy a x = act x a := rfl

lemma act_graded {j : ℕ} {x : A} (a : z ∈ graded L h n) (b : x ∈ L.grade j) :
    act x z ∈ graded L h (n+j) := by
  intro i
  rw [act_coeff]
  by_cases e : z i = 0
  · rw [e,zero_mul];exact AddSubgroup.zero_mem _
  · obtain ⟨l,k⟩ := degree_entry a i (mem_support_iff.mpr e)
    rw [part,ite_eq_left (by omega),show n+j-h i=n-h i+j by omega]
    exact L.mul k b

lemma act_low (x : A) (a : z ∈ low A h r) : act x z ∈ low A h r := diag_low _ a

def extend (g : I → I →₀ A) : (I →₀ A) →+ (I →₀ A) :=
  liftAddHom (fun i => actBy (g i))

lemma extend_single (g : I → I →₀ A) (i : I) (x : A) :
    extend g (single i x) = act x (g i) := liftAddHom_apply_single _ _ _

lemma extend_act (g : I → I →₀ A) (a : I →₀ A) (x : A) :
    extend g (act x a) = act x (extend g a) := by
  induction a using Finsupp.induction with
  | zero => simp
  | single_add i y _ _ _ ih =>
    rw [map_add,map_add,map_add,map_add,ih,act_single,extend_single,extend_single,acted]

end FiniteOrderTools.Wall
