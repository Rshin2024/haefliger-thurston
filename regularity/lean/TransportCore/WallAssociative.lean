import TransportCore.WallAugmentation

/-! Associativity by uniqueness of chains supported at the first vertex. -/
noncomputable section
namespace FiniteOrderTools.Refinement.Tuples
variable {X Y Z W : Type} {n m k : ℕ}


variable {U V : Type} (f : X → Y → U) (g : U → Z → W)
  (r : Y → Z → V) (s : X → V → W)
  (e : ∀ x y z, g (f x y) z = s x (r y z))
  {a : Normal X} {b : Normal Y} {c : Normal Z}

lemma assoc_boundary (ha : a ∈ level X n) (hb : b ∈ level Y m)
    (hx : mix g (mix f (d X a) b) c = mix s (d X a) (mix r b c))
    (hy : mix g (mix f a (d Y b)) c = mix s a (mix r (d Y b) c))
    (hz : mix g (mix f a b) (d Z c) = mix s a (mix r b (d Z c))) :
    d W (mix g (mix f a b) c) = d W (mix s a (mix r b c)) := by
  rw [mix_boundary _ (mix_grade _ ha hb),mix_boundary _ ha,mix_boundary _ ha,
    mix_boundary _ hb,mix_left_add,mix_left_sign,hx,hy,hz,mix_right_add,mix_right_sign,
    map_add,sign_add]
  abel

include e in
lemma assoc_based {x : X} {y : Y} {z : Z}
    (ax : a ∈ based x) (by' : b ∈ based y) (cz : c ∈ based z)
    (d : Tuples.d W (mix g (mix f a b) c) = Tuples.d W (mix s a (mix r b c))) :
    mix g (mix f a b) c = mix s a (mix r b c) := by
  have u := mix_based g (mix_based f ax by') cz
  rw [e] at u
  exact based_ext u (mix_based s ax (mix_based r by' cz)) d (by simp only [mix_eps,mul_assoc])

def Agree (N : ℕ) := ∀ {i j l : ℕ}, i+j+l ≤ N →
  ∀ {a b c}, a ∈ level X i → b ∈ level Y j → c ∈ level Z l →
    mix g (mix f a b) c = mix s a (mix r b c)

include e in
lemma assoc_word (N : ℕ) (ih : ∀ t < N, Agree f g r s t)
    (x : X) (xs : List X) (y : Y) (ys : List Y) (z : Z) (zs : List Z)
    (h : xs.length + ys.length + zs.length ≤ N) :
    mix g (mix f (simplex (x::xs)) (simplex (y::ys))) (simplex (z::zs)) =
      mix s (simplex (x::xs)) (mix r (simplex (y::ys)) (simplex (z::zs))) := by
  have a := gen_degree x xs
  have b := gen_degree y ys
  have c := gen_degree z zs
  apply assoc_based f g r s e (head_simplex x xs) (head_simplex y ys) (head_simplex z zs)
  apply assoc_boundary f g r s a b
  · cases xs with
    | nil => simp
    | cons t ts =>
      rw [List.length_cons] at h
      exact ih (ts.length + ys.length + zs.length) (by omega) le_rfl (d_level a) b c
  · cases ys with
    | nil => simp
    | cons t ts =>
      rw [List.length_cons] at h
      exact ih (xs.length + ts.length + zs.length) (by omega) le_rfl a (d_level b) c
  · cases zs with
    | nil => simp
    | cons t ts =>
      rw [List.length_cons] at h
      exact ih (xs.length + ys.length + ts.length) (by omega) le_rfl a b (d_level c)

include e in
theorem associative_graded (N : ℕ) : Agree f g r s N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro i j l h a b c ha hb hc
    induction ha using AddSubgroup.closure_induction with
    | zero => simp
    | neg _ _ ih => simp [ih]
    | add _ _ _ _ ih ik => simp only [mix_left_add,ih,ik]
    | mem _ h₁ =>
      obtain ⟨xl,hx,_,rfl⟩ := h₁
      obtain _|⟨x,xs⟩ := xl
      · simp
      rw [List.length_cons] at hx
      induction hb using AddSubgroup.closure_induction with
      | zero => simp
      | neg _ _ ih => simp [ih]
      | add _ _ _ _ ih ik => simp only [mix_left_add,mix_right_add,ih,ik]
      | mem _ h₂ =>
        obtain ⟨yl,hy,_,rfl⟩ := h₂
        obtain _|⟨y,ys⟩ := yl
        · simp
        rw [List.length_cons] at hy
        induction hc using AddSubgroup.closure_induction with
        | zero => simp
        | neg _ _ ih => simp [ih]
        | add _ _ _ _ ih ik => simp only [mix_right_add,ih,ik]
        | mem _ h₃ =>
          obtain ⟨zl,hz,_,rfl⟩ := h₃
          obtain _|⟨z,zs⟩ := zl
          · simp
          rw [List.length_cons] at hz
          exact assoc_word f g r s e N ih x xs y ys z zs (by omega)

include e in
theorem associative (a : Normal X) (b : Normal Y) (c : Normal Z) :
    mix g (mix f a b) c = mix s a (mix r b c) := by
  induction a using normal_induction with
  | zero => simp
  | neg _ ih => simp [ih]
  | add _ _ ih ik => simp only [mix_left_add,ih,ik]
  | init x xs =>
    induction b using normal_induction with
    | zero => simp
    | neg _ ih => simp [ih]
    | add _ _ ih ik => simp only [mix_left_add,mix_right_add,ih,ik]
    | init y ys =>
      induction c using normal_induction with
      | zero => simp
      | neg _ ih => simp [ih]
      | add _ _ ih ik => simp only [mix_right_add,ih,ik]
      | init z zs =>
        exact associative_graded f g r s e (xs.length+ys.length+zs.length) le_rfl
          (gen_degree x xs) (gen_degree y ys) (gen_degree z zs)

lemma product_assoc {G : Type} [Semigroup G] (a b c : Normal G) :
    product (product a b) c = product a (product b c) :=
  associative (·*·) (·*·) (·*·) (·*·) mul_assoc a b c

end FiniteOrderTools.Refinement.Tuples
