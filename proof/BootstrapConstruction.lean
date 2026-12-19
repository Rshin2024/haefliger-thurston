import BootstrapLimit

/-!
# Building the sequence from a local extension rule

This version is forward in time. The input gives just one initial state.
An arbitrary payload can hold the rest of the data at a stage, including
any history needed for the invariant. The extension hypothesis has access
to the current stage only. A total recursion is obtained by a zero-norm
fallback. The induction proves that all the genuine extension conditions
hold at every stage, so the resulting trajectory always satisfies the
requested relation on states.
-/

noncomputable section
open Filter Real
open scoped Topology

namespace HaefligerThurston.Bootstrap

namespace Tower

variable {p : Parameters} {X Y : Tower p} {i : ℕ}

/-- Values at earlier and later stages are irrelevant to the step at i. -/
structure SameAt (X Y : Tower p) (i : ℕ) : Prop where
  time : X.T i = Y.T i
  values : X.M i = Y.M i
  constants : X.c = Y.c
  width : X.w i = Y.w i
  cap : X.cap i = Y.cap i

lemma SameAt.eligible (same : X.SameAt Y i) : X.Eligible i = Y.Eligible i := by
  funext r
  unfold Eligible
  rw [same.values, same.time, same.constants]

lemma SameAt.order (same : X.SameAt Y i) : X.order i = Y.order i := by
  classical
  unfold Tower.order
  rw [same.cap]
  exact congrArg (fun P : ℕ → Prop => Nat.findGreatest P (Y.cap i)) same.eligible

lemma SameAt.L (same : X.SameAt Y i) : X.L i = Y.L i := by
  unfold Tower.L exponent
  rw [same.time, same.order]

lemma SameAt.H (same : X.SameAt Y i) : X.H i = Y.H i := by
  unfold Tower.H
  rw [same.L]

lemma SameAt.h (same : X.SameAt Y i) : X.h i = Y.h i := by
  unfold Tower.h
  rw [same.H]

lemma SameAt.upper (same : X.SameAt Y i) (r : ℕ) : X.upper i r = Y.upper i r := by
  unfold Tower.upper
  rw [same.constants, same.time, same.values, same.H]

lemma SameAt.ready (same : X.SameAt Y i) (r : X.Ready i) : Y.Ready i := by
  have good (q : ℕ) : X.Good i q = Y.Good i q := by
    unfold Good
    rw [same.cap, same.eligible]
  refine ⟨(good _).mp r.base, ?_, ?_, ?_, ?_⟩
  · rw [← same.width, ← same.time]
    exact r.width
  · rw [← same.order, ← good]
    exact r.selected
  · rw [← same.h, ← same.time]
    exact r.radius
  · unfold Tail
    rw [← same.constants, ← same.time, ← same.values, ← same.order, ← same.L]
    exact r.tail

end Tower

universe u

structure Stage (α : Type u) where
  payload : α
  M : ℕ → ℝ
  w : ℝ
  nn : ∀ r, 0 ≤ M r
  wnn : 0 ≤ w

/-- Initial scalar data. No sequence of future high norms or widths. -/
structure Seed (p : Parameters) (α : Type u) where
  start : Stage α
  T₀ : ℝ
  c : ℕ → ℝ
  cap₀ : ℕ
  cnn : ∀ r, 0 ≤ c r
  large : 2 ≤ T₀
  cheap : 1 ≤ p.ε * T₀
  roundSmall : p.cost ≤ (p.ε/2)*T₀
  roundBase : (p.r₀ : ℝ)*p.cost ≤ T₀
  capBase : p.r₀ ≤ cap₀
  initNorm : start.M p.r₀ ≤ exp (p.B * T₀)
  initConst : c p.r₀ ≤ exp T₀
  initWidth : start.w ≤ T₀

namespace Seed

variable {p : Parameters} {α : Type u} (a : Seed p α)

def asTower (S : ℕ → Stage α) (hs : S 0 = a.start) : Tower p where
  T i := p.κ^i * a.T₀
  c := a.c
  M i := (S i).M
  w i := (S i).w
  cap i := a.cap₀ + i
  Mnn i := (S i).nn
  wnn i := (S i).wnn
  cnn := a.cnn
  geometric i := by rw [pow_succ]; ring
  large := by simpa using a.large
  cheap := by simpa using a.cheap
  roundSmall := by simpa using a.roundSmall
  roundBase := by simpa using a.roundBase
  capBase := a.capBase
  capMono := fun _ _ le => Nat.add_le_add_left le _
  capUnbounded := tendsto_atTop_mono (fun i => Nat.le_add_left i a.cap₀) tendsto_id
  initNorm := by simpa [hs] using a.initNorm
  initConst := by simpa using a.initConst
  initWidth := by simpa [hs] using a.initWidth

/-- A way to evaluate the scalar formulas at a single state. Only the
i-th coordinates are used when evaluating a step at stage i. -/
def view (s : Stage α) : Tower p :=
  a.asTower (fun j => if j = 0 then a.start else s) (by simp)

lemma sameAt (S : ℕ → Stage α) (hs : S 0 = a.start) (i : ℕ) :
    (a.asTower S hs).SameAt (a.view (S i)) i := by
  have eq : S i = (if i = 0 then a.start else S i) := by
    split
    · subst i; exact hs
    · rfl
  exact ⟨rfl, congrArg Stage.M eq, rfl, congrArg Stage.w eq, rfl⟩

/-- The local numerical condition on a candidate successor t. -/
def Step (i : ℕ) (s t : Stage α) : Prop :=
  (∀ r, p.r₀ ≤ r → t.M r ≤ (a.view s).upper i r) ∧
    t.w ≤ p.d * (a.view s).w i + p.A * (1 + (a.view s).h i)

private lemma fallback (i : ℕ) (s : Stage α) : ∃ t, a.Step i s t := by
  refine ⟨⟨a.start.payload, fun _ => 0, 0, fun _ => le_refl _, le_refl _⟩, ?_, ?_⟩
  · intro r _
    have hn := (a.view s).Mnn i r
    have hc := (a.view s).cnn r
    change 0 ≤ (a.view s).upper i r
    unfold Tower.upper
    positivity
  · exact add_nonneg (mul_nonneg p.dnn ((a.view s).wnn i))
      (mul_nonneg p.Ann (add_nonneg zero_le_one ((a.view s).h_nn i)))

/-- Given any valid current state satisfying the one-step prerequisites,
supply one valid successor with the indicated relation and scalar estimates.
The invariant I and the relation R need not encode any limiting behavior. -/
theorem build (I : ℕ → Stage α → Prop) (R : ℕ → Stage α → Stage α → Prop)
    (init : I 0 a.start)
    (extend : ∀ i s, (i = 0 → s = a.start) → I i s → (a.view s).Ready i →
      ∃ t, a.Step i s t ∧ I (i+1) t ∧ R i s t) :
    ∃ S : ℕ → Stage α, ∃ hs : S 0 = a.start,
      (∀ i, I i (S i) ∧ R i (S i) (S (i+1))) ∧
      (a.asTower S hs).LocalBounds ∧ (∀ i, (a.asTower S hs).Ready i) ∧
      Tendsto (a.asTower S hs).order atTop atTop ∧
      Tendsto (fun i => (a.asTower S hs).h i / (a.asTower S hs).T i) atTop (𝓝 0) ∧
      Tendsto (fun i => (S i).w / (a.asTower S hs).T i) atTop (𝓝 0) := by
  classical
  let OK := fun i s => (i = 0 → s = a.start) ∧ I i s ∧ (a.view s).Ready i
  have total (i : ℕ) (s : Stage α) :
      ∃ t, a.Step i s t ∧ (OK i s → I (i+1) t ∧ R i s t) := by
    by_cases h : OK i s
    · obtain ⟨t,bd,v⟩ := extend i s h.1 h.2.1 h.2.2
      exact ⟨t,bd,fun _ => v⟩
    · obtain ⟨t,bd⟩ := a.fallback i s
      exact ⟨t,bd,fun ok => (h ok).elim⟩
  choose next hnext using total
  let S : ℕ → Stage α := Nat.rec a.start next
  have hs : S 0 = a.start := rfl
  have link (i : ℕ) : a.Step i (S i) (S (i+1)) ∧
      (OK i (S i) → I (i+1) (S (i+1)) ∧ R i (S i) (S (i+1))) := hnext i (S i)
  have est : (a.asTower S hs).LocalBounds := by
    constructor
    · intro i _ r hr
      exact ((link i).1.1 r hr).trans_eq ((a.sameAt S hs i).upper r).symm
    · intro i _
      have same := a.sameAt S hs i
      rw [same.width, same.h]
      exact (link i).1.2
  obtain ⟨ready, _, orders, radii, widths⟩ := (a.asTower S hs).adaptive_bootstrap est
  have ok (i : ℕ) (valid : I i (S i)) : OK i (S i) :=
    ⟨fun e => e.symm ▸ hs, valid, (a.sameAt S hs i).ready (ready i)⟩
  have allI (i : ℕ) : I i (S i) := by
    induction i with
    | zero => exact init
    | succ i ih => exact ((link i).2 (ok i ih)).1
  exact ⟨S, hs, fun i => ⟨allI i, ((link i).2 (ok i (allI i))).2⟩,
    est, ready, orders, radii, widths⟩

end Seed
end HaefligerThurston.Bootstrap
