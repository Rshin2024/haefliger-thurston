import FirstOrder.SBase

/-! Physical placements of sites and the finitely many nodes above each site. -/
noncomputable section
namespace HTFirst.S
open FiniteTransport Filter Metric

variable {n : ℕ} {I D : Type} {Q : I × D → ℝ}

/-- Every site is active in the placement of a safe list. -/
def Safe.place {u : Site n I D} (h : Safe Q u) (hQ : ∀ s, 1 ≤ Q s) :
    A.Place n I D where
  c i d := u.c (i,d)
  l i d := u.l (i,d)
  P := Q
  active _ _ := True
  hl i d := h.pos (i,d)
  hP := hQ
  sep i _ _ hne _ _ := h.sep i hne
  bdd i := ⟨2, fun d _ => h.bdd (i,d)⟩
  small ε hε := (h.small ε hε).mono fun _ hz _ => hz

namespace Track

variable (t : Track n I D Q)

/-- The nodes of a track above one given site form a finite set. -/
private theorem nodes_finite (s : I × D) :
    {z : I × D × ℕ | (z.1,z.2.1) = s ∧ z.2.2 ≤ t.len s}.Finite := by
  refine ((Set.finite_Iic (t.len s)).image (fun j => (s.1,s.2,j))).subset ?_
  rintro ⟨i,d,j⟩ ⟨rfl,hj⟩
  exact ⟨j,hj,rfl⟩

/-- Only the indices up to the endpoint participate in the placement. -/
def place (hQ : ∀ s, 1 ≤ Q s) : A.Place n I (D × ℕ) where
  c i p := t.c (i,p.1) p.2
  l i p := t.l (i,p.1) p.2
  P z := Q (z.1,z.2.1)
  active i p := p.2 ≤ t.len (i,p.1)
  hl i p := t.pos (i,p.1) p.2
  hP z := hQ (z.1,z.2.1)
  sep i a b hne ha hb := t.sep i a.1 b.1 a.2 b.2 ha hb hne
  bdd i := ⟨2, fun p hp => t.bdd (i,p.1) p.2 hp⟩
  small ε hε := by
    have hbad := eventually_cofinite.mp (t.small ε hε)
    apply eventually_cofinite.mpr
    refine (hbad.biUnion fun s _ => t.nodes_finite s).subset ?_
    rintro ⟨i,d,j⟩ h
    have hj : j ≤ t.len (i,d) := by
      by_contra hnot
      exact h (fun hj => (hnot hj).elim)
    apply Set.mem_iUnion₂.mpr
    exact ⟨(i,d), fun hs => h (fun h' => hs j h'), rfl, hj⟩

theorem first_safe : Safe Q t.first where
  pos s := t.pos s 0
  sep i a b hne := t.sep i a b 0 0 (Nat.zero_le _) (Nat.zero_le _)
    (fun h => hne (congrArg Prod.fst h))
  bdd s := t.bdd s 0 (Nat.zero_le _)
  small ε hε := (t.small ε hε).mono fun _ hs => hs 0 (Nat.zero_le _)

theorem last_safe : Safe Q t.last where
  pos s := t.pos s (t.len s)
  sep i a b hne := t.sep i a b (t.len (i,a)) (t.len (i,b)) le_rfl le_rfl
    (fun h => hne (congrArg Prod.fst h))
  bdd s := t.bdd s (t.len s) le_rfl
  small ε hε := (t.small ε hε).mono fun s hs => hs (t.len s) le_rfl

open scoped Classical in
/-- Read the original site precisely at the selected active nodes. -/
def pick (S : Set ((I × D) × ℕ)) (z : I × D × ℕ) : Option (I × D) :=
  if z.2.2 ≤ t.len (z.1,z.2.1) ∧ ((z.1,z.2.1),z.2.2) ∈ S then
    some (z.1,z.2.1)
  else none

theorem pick_fin (S : Set ((I × D) × ℕ)) :
    ∀ u, ((t.pick S) ⁻¹' {some u}).Finite := by
  intro u
  refine (t.nodes_finite u).subset ?_
  intro z hz
  change t.pick S z = some u at hz
  unfold pick at hz
  split at hz
  · rename_i h
    have hu := Option.some.inj hz
    exact ⟨hu, hu ▸ h.1⟩
  · contradiction

end Track
end HTFirst.S

