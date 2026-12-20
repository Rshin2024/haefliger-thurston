import TransportCore.WallAssociative

/-! The symmetry of the shuffle has precisely the Koszul sign. -/
noncomputable section
namespace FiniteOrderTools.Refinement.Tuples
variable {X Y Z W : Type} {n m k : ℕ}


variable (f : X → Y → Z) {a : Normal X} {b : Normal Y}

lemma sign_outer (z : Normal X) (i j : ℕ) :
    sign _ (i+j) (sign _ j z) = sign _ i z := by
  rw [sign_add,sign_twice]

lemma swap_boundary (ha : a ∈ level X n) (hb : b ∈ level Y m)
    (da : mix f (d _ a) b = sign _ (n*m) (sign _ m (mix (flip f) b (d _ a))))
    (db : sign _ n (mix f a (d _ b)) = sign _ (n*m) (mix (flip f) (d _ b) a)) :
    d Z (mix f a b) = d Z (sign _ (n*m) (mix (flip f) b a)) := by
  rw [mix_boundary f ha,sign_natural,mix_boundary _ hb,map_add,da,db,add_comm]

lemma swap_based {x : X} {y : Y}
    (ax : a ∈ based x) (by' : b ∈ based y)
    (ha : a ∈ level X n) (_hb : b ∈ level Y m)
    (e : d Z (mix f a b) = d Z (sign _ (n*m) (mix (flip f) b a))) :
    mix f a b = sign _ (n*m) (mix (flip f) b a) := by
  refine based_ext (mix_based f ax by') (sign_mem _ (mix_based (flip f) by' ax)) e ?_
  rw [mix_eps,sign_natural,mix_eps]
  cases n with
  | zero => rw [zero_mul,sign_zero,mul_comm]
  | succ n => rw [level_eps ha (Nat.succ_pos _),zero_mul,mul_zero,map_zero]

def Swap (N : ℕ) := ∀ {i j : ℕ}, i+j ≤ N →
  ∀ {a b}, a ∈ level X i → b ∈ level Y j →
    mix f a b = sign _ (i*j) (mix (flip f) b a)

lemma swap_word (N : ℕ) (ih : ∀ t < N, Swap f t)
    (x : X) (xs : List X) (y : Y) (ys : List Y)
    (h : xs.length + ys.length ≤ N) :
    mix f (simplex (x::xs)) (simplex (y::ys)) =
      sign _ (xs.length*ys.length) (mix (flip f) (simplex (y::ys)) (simplex (x::xs))) := by
  have a := gen_degree x xs
  have b := gen_degree y ys
  apply swap_based f (head_simplex x xs) (head_simplex y ys) a b
  apply swap_boundary f a b
  · cases xs with
    | nil => simp
    | cons z zs =>
      rw [List.length_cons] at h ⊢
      rw [Nat.succ_mul,sign_outer]
      exact ih (zs.length+ys.length) (by omega) le_rfl (d_level a) b
  · cases ys with
    | nil => simp
    | cons z zs =>
      rw [List.length_cons] at h ⊢
      rw [ih (xs.length+zs.length) (by omega) le_rfl a (d_level b),
        ←sign_add,Nat.mul_succ,Nat.add_comm]

theorem swap_all (N : ℕ) : Swap f N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro i j h a b ha hb
    induction ha using AddSubgroup.closure_induction with
    | zero => simp
    | neg _ _ ih => simp [ih]
    | add _ _ _ _ ih ik => simp only [mix_left_add,mix_right_add,map_add,ih,ik]
    | mem _ h₁ =>
      obtain ⟨xl,hx,_,rfl⟩ := h₁
      obtain _|⟨x,xs⟩ := xl
      · simp
      have px : xs.length = i := Nat.succ.inj hx
      induction hb using AddSubgroup.closure_induction with
      | zero => simp
      | neg _ _ ih => simp [ih]
      | add _ _ _ _ ih ik => simp only [mix_left_add,mix_right_add,map_add,ih,ik]
      | mem _ h₂ =>
        obtain ⟨yl,hy,_,rfl⟩ := h₂
        obtain _|⟨y,ys⟩ := yl
        · simp
        have py : ys.length = j := Nat.succ.inj hy
        rw [←px,←py]
        exact swap_word f N ih x xs y ys (by omega)

theorem symmetry (ha : a ∈ level X n) (hb : b ∈ level Y m) :
    mix f a b = sign _ (n*m) (mix (flip f) b a) :=
  swap_all f _ le_rfl ha hb

end FiniteOrderTools.Refinement.Tuples
