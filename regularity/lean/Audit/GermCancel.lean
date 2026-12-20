import Audit.Germ

/-! # Unique products, cancellation and reversal of composable arrows -/

namespace RegularityProfile.Audit
variable [Regularity] {n : ℕ}

theorem composite_existsUnique_iff (a b : Arrow n) :
    (∃! c, Composite a b c) ↔ target a = source b := by
  constructor
  · rintro ⟨c,h,_⟩
    exact composite_match h
  · intro e
    exact ⟨_,compG_sound e,fun _ h => (compG_eq h).symm⟩

theorem invG_compG_left {a b : Arrow n} (e : target a = source b) :
    compG (invG a) (compG a b) = b := by
  rw [← compG_assoc (target_invG a) e, invG_compG, e, identity_compG]

theorem compG_invG_right {a b : Arrow n} (e : target a = source b) :
    compG (compG a b) (invG b) = a := by
  rw [compG_assoc e (source_invG b).symm, compG_invG, ← e, compG_identity]

theorem compG_cancel_first {a b c : Arrow n} (e : target a = source b)
    (u : target a = source c) (h : compG a b = compG a c) : b = c :=
  (invG_compG_left e).symm.trans ((congrArg (compG (invG a)) h).trans (invG_compG_left u))

theorem compG_cancel_last {a b c : Arrow n} (e : target a = source c)
    (u : target b = source c) (h : compG a c = compG b c) : a = b :=
  (compG_invG_right e).symm.trans
    ((congrArg (fun v => compG v (invG c)) h).trans (compG_invG_right u))

theorem unique_inverse {a b : Arrow n} (h : Composite a b (identity (source a))) :
    b = invG a :=
  compG_cancel_first (composite_match h) (source_invG a).symm
    ((compG_eq h).trans (compG_invG a).symm)

theorem invG_identity (x : E n) : invG (identity x) = identity x := by
  symm
  apply unique_inverse
  exact composite_iff.mpr ⟨rfl,identity_compG (identity x)⟩

theorem invG_reverse {a b : Arrow n} (e : target a = source b) :
    invG (compG a b) = compG (invG b) (invG a) := by
  have h : target (invG b) = source (invG a) := by
    rw [target_invG,source_invG,e]
  have k : target (compG a b) = source (invG b) := by
    rw [target_compG e,source_invG]
  symm
  apply unique_inverse
  apply composite_iff.mpr
  constructor
  · exact k.trans (source_compG h).symm
  · rw [← compG_assoc k h,compG_invG_right e,compG_invG,source_compG e]

end RegularityProfile.Audit
