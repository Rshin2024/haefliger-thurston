import Range.PFlag

/-! Restriction of flags, the initial arrow, and the dimension bound. -/
namespace HTRange.Flag
variable {p B h k l : ℕ}

@[ext] theorem ext {α β : Flag p B h}
    (ho : ∀ i, α.obj i = β.obj i)
    (ha : ∀ i j (e : i ≤ j), HEq (α.arrow i j e) (β.arrow i j e)) : α = β := by
  cases α with
  | mk A a _ _ _ =>
    cases β with
    | mk C c _ _ _ =>
      have he : A = C := funext ho
      subst C
      have he' : a = c := by
        funext i j e
        exact eq_of_heq (ha i j e)
      subst c
      rfl

@[simp] theorem restrict_obj (α : Flag p B h) (f : Fin (k+1) ↪o Fin (h+1))
    (i : Fin (k+1)) : (α.restrict f).obj i = α.obj (f i) := rfl

@[simp] theorem restrict_dim (α : Flag p B h) (f : Fin (k+1) ↪o Fin (h+1))
    (i : Fin (k+1)) : (α.restrict f).dim i = α.dim (f i) := rfl

@[simp] theorem face_obj (α : Flag p B (h+1)) (i : Fin (h+2)) (j : Fin (h+1)) :
    (α.face i).obj j = α.obj (i.succAbove j) := rfl

@[simp] theorem restrict_restrict (α : Flag p B h)
    (f : Fin (k+1) ↪o Fin (h+1)) (g : Fin (l+1) ↪o Fin (k+1)) :
    (α.restrict f).restrict g = α.restrict (g.trans f) := rfl

theorem initial_trans (α : Flag p B h)
    (f : Fin (k+1) ↪o Fin (h+1)) (g : Fin (l+1) ↪o Fin (k+1)) :
    (α.initial f).trans ((α.restrict f).initial g) = α.initial (g.trans f) :=
  α.comp 0 (f 0) (f (g 0)) (Fin.zero_le _) (f.monotone (Fin.zero_le _))

theorem dim_strictAnti (α : Flag p B h) : StrictAnti α.dim :=
  fun i j e => α.strict i j e

theorem dim_injective (α : Flag p B h) : Function.Injective α.dim :=
  α.dim_strictAnti.injective

theorem last_add_le (α : Flag p B h) : α.last.dim + h ≤ p+1 := by
  have bound (i : ℕ) (hi : i ≤ h) :
      (α.obj ⟨i, Nat.lt_succ_of_le hi⟩).dim + i ≤ p+1 := by
    induction i with
    | zero => exact (α.obj ⟨0, Nat.lt_succ_of_le hi⟩).le
    | succ i ih =>
      have prev := ih (Nat.le_of_succ_le hi)
      have step := α.strict ⟨i, by omega⟩ ⟨i+1, by omega⟩ (Nat.lt_succ_self i)
      omega
  exact bound h le_rfl

@[simp] theorem point_eq (α : Flag p B 0) : point α.first = α := by
  apply ext
  · intro i
    have hi : i = 0 := by omega
    subst i
    rfl
  · intro i j e
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst i
    subst j
    exact heq_of_eq (α.refl 0).symm

end HTRange.Flag
