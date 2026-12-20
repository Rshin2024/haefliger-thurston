import FiniteDirect.SumWords

/-!
# Cancellation by two commuting shifts and conditional splitting

For each projected relator we allow a fresh packing, a fresh finite
partition of the rows into types, and a fresh change of coordinates J.
-/

namespace FiniteOrderTools.Summation
noncomputable section
variable {G E F : Type} [Group G] [Group E] [Group F]

namespace Packing
variable {C : Central E G} (B : Packing C F) {w v : Table F}

/-- The type of a move is allowed to depend on the sequence index ν
as well as the row number. There is a single finite bound for their number. -/
structure Program (w v : Table F) where
  count : ℕ
  key : Row → ℕ
  bound : ∀ i, key i < count
  step : ∀ k < count, B.Move (w.select (fun i => key i = k)) (v.select (fun i => key i = k))

namespace Program
variable {B} (P : B.Program w v)

lemma initial_segment (hw : B.Good w) (hv : B.Good v) (n : ℕ) (hn : n ≤ P.count) :
    B.Z (w.select (fun i => P.key i < n)) = B.Z (v.select (fun i => P.key i < n)) := by
  induction n with
  | zero =>
    have empty (x : Table F) : x.select (fun i => P.key i < 0) = Table.blank := by
      have h (g : Grid F) : mask (rows (fun i => P.key i < 0)) g = 1 := by
        funext i j
        simp [mask,rows]
      simp only [Table.select,Table.blank,h]
    rw [empty,empty]
  | succ n ih =>
    have hs : (fun i => P.key i < n+1) = (fun i => P.key i < n ∨ P.key i = n) := by
      funext i
      exact propext (by omega)
    have hd : ∀ i, P.key i < n → ¬P.key i = n := fun _ h => h.ne
    have hstep := (P.step n hn).preserves (hw.select _) (hv.select _)
    rw [hs,B.Z_partition hw hd,B.Z_partition hv hd, ih (by omega),hstep]

include P in
theorem preserves (hw : B.Good w) (hv : B.Good v) : B.Z w = B.Z v := by
  have allRows (x : Table F) : x.select (fun i => P.key i < P.count) = x := by
    have h (g : Grid F) : mask (rows (fun i => P.key i < P.count)) g = g := by
      funext i j
      exact ite_eq_left (show rows (fun i => P.key i < P.count) i j from P.bound i)
    simp [Table.select,h]
  have h := P.initial_segment hw hv P.count le_rfl
  rwa [allRows,allRows] at h

end Program

theorem two_shifts (hp : Perfect G) (hw : B.Good w) (P : B.Program w w.next) :
    B.Z (w.select (fun i => i.2 = 0)) = 1 :=
  B.Z_cancel hp hw (P.preserves hw hw.next)

end Packing

/-- The input from the replacement and packing constructions.
All replacements are supplied on raw grids, using free word identities. -/
structure Trace (C : Central E G) (F : Type) [Group F] (l : Word E) where
  B : Packing C F
  w : Table F
  J : MulAut E
  good : B.Good w
  first : B.Initial w l J
  steps : B.Program w w.next

variable {C : Central E G}

/-- A single whole trace kills its lifted relator. -/
theorem Trace.kills {l : Word E} (t : Trace C F l) (hp : Perfect G) : val l = 1 :=
  t.first.kills hp t.good (t.steps.preserves t.good t.good.next)

/-- Conditional algebraic form of Proposition prop:sum.
It is enough to construct a packed replacement trace for each relator. -/
theorem splitting (C : Central E G) (F : Type) [Group F] (hp : Perfect G)
    (traces : ∀ l : Word E, C.p (val l) = 1 → Nonempty (Trace C F l)) :
    ∃ s : G →* E, Function.RightInverse s C.p := by
  apply C.splits hp
  intro l hl
  obtain ⟨t⟩ := traces l hl
  exact t.kills hp

end
end FiniteOrderTools.Summation
