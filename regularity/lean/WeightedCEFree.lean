import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Module.Submodule.Lattice

/-!
# Homogeneous lifts on a free row

The scalar ring may be noncommutative. To use right Weyl–Laurent modules,
take R to be the opposite ring. The module A denotes the direct sum of
the row in all homological degrees. Its basis is homogeneous in both
homological and internal degree. The projection is only used on individual
lifts and need not be R-linear.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section

variable {R A ι : Type} [Ring R] [AddCommGroup A] [Module R A]

def slice (b : Module.Basis ι R A) (i : ι → ℕ) (p : ℕ) : Submodule R A :=
  Submodule.span R {x | ∃ j, i j = p ∧ x = b j}

structure Row (R A ι : Type) [Ring R] [AddCommGroup A] [Module R A] where
  b : Module.Basis ι R A
  i : ι → ℕ
  wt : ι → ℤ
  scalars : ℤ → AddSubgroup R
  piece : ℕ → ℤ → AddSubgroup A
  basis_mem : ∀ j, b j ∈ piece (i j) (wt j)
  degree : ∀ p w, ∀ x ∈ piece p w, x ∈ slice b i p
  coords : ∀ p w, ∀ x ∈ piece p w, ∀ j ∈ (b.repr x).support,
    i j = p ∧ b.repr x j ∈ scalars (w - wt j)
  action : ∀ p w t, ∀ r ∈ scalars t, ∀ x ∈ piece p w, r • x ∈ piece p (t+w)
  D : A →ₗ[R] A
  sq : ∀ x, D (D x) = 0
  bottom : ∀ x ∈ slice b i 0, D x = 0
  diff : ∀ p w, ∀ x ∈ piece (p+1) w, D x ∈ piece p w
  proj : ℕ → ℤ → A → A
  proj_mem : ∀ p w x, proj p w x ∈ piece p w
  proj_eq : ∀ p w, ∀ x ∈ piece p w, proj p w x = x
  proj_diff : ∀ p w x, D (proj (p+1) w x) = proj p w (D x)

namespace Row

variable (C : Row R A ι) {n p : ℕ} {w : ℤ}

abbrev col (p : ℕ) := slice C.b C.i p

lemma col_mem (j : ι) : C.b j ∈ C.col (C.i j) :=
  C.degree _ _ _ (C.basis_mem j)

lemma by_col {T : Submodule R A} (f : A →ₗ[R] A) {x : A} (hx : x ∈ C.col p)
    (h : ∀ j, C.i j = p → f (C.b j) ∈ T) : f x ∈ T := by
  refine show x ∈ T.comap f from Submodule.span_le.mpr ?_ hx
  rintro _ ⟨j,hj,rfl⟩
  exact h j hj

lemma eq_col {x : A} (hx : x ∈ C.col p) (f g : A →ₗ[R] A)
    (h : ∀ j, C.i j = p → f (C.b j) = g (C.b j)) : f x = g x := by
  apply sub_eq_zero.mp
  exact C.by_col (T := ⊥) (f-g) hx (fun j hj => by rw [Submodule.mem_bot,LinearMap.sub_apply,h j hj,sub_self])

lemma D_col {x : A} (hx : x ∈ C.col (p+1)) : C.D x ∈ C.col p := by
  refine C.by_col C.D hx ?_
  intro j hj
  have e := C.basis_mem j
  rw [hj] at e
  exact C.degree _ _ _ (C.diff _ _ _ e)

/-- Exactness below the strict bound n. A global preimage suffices. -/
def Exact (n : ℕ) : Prop :=
  ∀ p < n, ∀ x ∈ C.col p, C.D x = 0 → ∃ y, C.D y = x

lemma lift_piece (ex : C.Exact n) (hp : p < n) {x : A} (hx : x ∈ C.piece p w)
    (hc : C.D x = 0) : ∃ y ∈ C.piece (p+1) w, C.D y = x := by
  obtain ⟨y,hy⟩ := ex p hp x (C.degree _ _ _ hx) hc
  exact ⟨_,C.proj_mem (p+1) w y, by rw [C.proj_diff,hy,C.proj_eq _ _ _ hx]⟩

def Raises (h : A →ₗ[R] A) : Prop :=
  ∀ p w, ∀ x ∈ C.piece p w, h x ∈ C.piece (p+1) w

lemma raises_of_basis (h : A →ₗ[R] A) (hb : ∀ j, h (C.b j) ∈ C.piece (C.i j+1) (C.wt j)) :
    C.Raises h := by
  intro p w x hx
  have e := C.b.linearCombination_repr x
  rw [Finsupp.linearCombination_apply,Finsupp.sum] at e
  rw [← e,map_sum]
  refine AddSubgroup.sum_mem _ ?_
  intro j hj
  obtain ⟨hi,hr⟩ := C.coords p w x hx j hj
  rw [map_smul]
  have hm := C.action _ _ _ _ hr _ (hb j)
  rwa [hi,sub_add_cancel] at hm

lemma raises_col {h : A →ₗ[R] A} (hr : C.Raises h) {x : A} (hx : x ∈ C.col p) :
    h x ∈ C.col (p+1) := by
  refine C.by_col h hx ?_
  intro j hj
  rw [← hj]
  exact C.degree _ _ _ (hr _ _ _ (C.basis_mem j))

def Contracts (h : A →ₗ[R] A) (n : ℕ) : Prop :=
  ∀ p < n, ∀ x ∈ C.col p, C.D (h x) + h (C.D x) = x

lemma next_lift (ex : C.Exact (n+1)) {h : A →ₗ[R] A} (hr : C.Raises h)
    (hc : C.Contracts h n) {x : A} (hx : x ∈ C.piece n w) :
    ∃ y ∈ C.piece (n+1) w, C.D y = x - h (C.D x) := by
  apply C.lift_piece ex (Nat.lt_succ_self n)
  · refine AddSubgroup.sub_mem _ hx ?_
    cases n with
    | zero =>
      rw [C.bottom x (C.degree _ _ _ hx),map_zero]
      exact AddSubgroup.zero_mem _
    | succ p => exact hr _ _ _ (C.diff _ _ _ hx)
  · rw [map_sub,sub_eq_zero]
    cases n with
    | zero => rw [C.bottom x (C.degree _ _ _ hx),map_zero,map_zero]
    | succ p =>
      have a := hc p (Nat.lt_succ_self p) _ (C.degree _ _ _ (C.diff _ _ _ hx))
      rw [C.sq,map_zero,add_zero] at a
      exact a.symm

theorem free_lift (n : ℕ) (ex : C.Exact n) : ∃ h, C.Raises h ∧ C.Contracts h n := by
  induction n with
  | zero =>
    exact ⟨0,fun _ _ _ _ => AddSubgroup.zero_mem _,fun _ hp => (Nat.not_lt_zero _ hp).elim⟩
  | succ n ih =>
    obtain ⟨h,hr,hc⟩ := ih (fun p hp => ex p (by omega))
    have each (j : ι) : ∃ y ∈ C.piece (C.i j+1) (C.wt j),
        (C.i j = n → C.D y = C.b j - h (C.D (C.b j))) ∧
        (C.i j ≠ n → y = h (C.b j)) := by
      by_cases he : C.i j = n
      · have a := C.basis_mem j
        rw [he] at a
        obtain ⟨y,hy,ey⟩ := C.next_lift ex hr hc a
        exact ⟨y,by rwa [he],fun _ => ey,fun hn => (hn he).elim⟩
      · exact ⟨_,hr _ _ _ (C.basis_mem j),fun he' => (he he').elim,fun _ => rfl⟩
    choose g hg eg using each
    let H := C.b.constr ℕ g
    have gen (j : ι) : H (C.b j) = g j := C.b.constr_basis ℕ g j
    have old {p : ℕ} (hp : p < n) {x : A} (hx : x ∈ C.col p) : H x = h x := by
      refine C.eq_col hx H h ?_
      intro j hj
      rw [gen]
      exact (eg j).2 (by omega)
    refine ⟨H,C.raises_of_basis _ (by intro j; rw [gen]; exact hg j),?_⟩
    intro p hp x hx
    have low : H (C.D x) = h (C.D x) := by
      cases p with
      | zero => rw [C.bottom x hx,map_zero,map_zero]
      | succ p => exact old (by omega) (C.D_col hx)
    rw [low]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hp) with hlt|rfl
    · rw [old hlt hx]; exact hc _ hlt x hx
    · apply eq_sub_iff_add_eq.mp
      refine C.eq_col hx (C.D ∘ₗ H) (LinearMap.id - h ∘ₗ C.D) ?_
      intro j hj
      rw [LinearMap.comp_apply,gen,(eg j).1 hj]; rfl

end Row
end
end HaefligerThurston.WeightedCE
