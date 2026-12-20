import FirstOrder.GStep

/-! # Adaptively refined cycles and their successive vertical prisms -/
noncomputable section
namespace HTFirst.Time
variable {n p : ℕ} {I : Type}

private abbrev Level (n p : ℕ) (I : Type) (i : ℕ) :=
  {z : (obj n I).Ch (p+1) // (obj n I).d p z = 0 ∧ ∀ T ∈ z.support, Size i T}

private theorem next_level (i : ℕ) (z : Level n p I i) :
    ∃ y : Level n p I (i+1), ∃ w : (obj n I).Ch (p+2),
      (obj n I).d (p+1) w = z.val - y.val ∧ ∀ T ∈ w.support, Size i T := by
  obtain ⟨y,w,hy,hs,hw,ht⟩ := refine_step i z.val z.property.1 z.property.2
  exact ⟨⟨y,hy,hs⟩,w,hw,ht⟩

/-- Each step chooses a finite subdivision depth for the current cycle. -/
theorem successive (x : (obj n I).Ch (p+1)) (hx : (obj n I).d p x = 0) :
    ∃ (z : ℕ → (obj n I).Ch (p+1)) (v : ℕ → (obj n I).Ch (p+2)), z 0 = x ∧
      (∀ i, (obj n I).d p (z i) = 0) ∧
      (∀ i, ∀ T ∈ (z i).support, Size i T) ∧
      (∀ i, (obj n I).d (p+1) (v i) = z i - z (i+1)) ∧
      (∀ i, ∀ T ∈ (v i).support, Size i T) := by
  let start : Level n p I 0 := ⟨x,hx,fun _ _ => .inl rfl⟩
  let u : ∀ i, Level n p I i :=
    Nat.rec (motive := Level n p I) start fun i y => (next_level i y).choose
  have step (i : ℕ) : ∃ w : (obj n I).Ch (p+2),
      (obj n I).d (p+1) w = (u i).val - (u (i+1)).val ∧ ∀ T ∈ w.support, Size i T :=
    (next_level i (u i)).choose_spec
  choose v hv ht using step
  exact ⟨fun i => (u i).val,v,rfl,fun i => (u i).property.1,fun i => (u i).property.2,hv,ht⟩

end HTFirst.Time
