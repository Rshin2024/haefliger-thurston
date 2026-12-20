import RapidBox

/-! Input to the rewriting step. Each germ relator is represented by
ordinary rows supported in the unit ball. We require closure on a tail
only, before invoking the rewriting step. -/
noncomputable section
namespace HaefligerThurston.Rapid
open HaefligerThurston.Local HaefligerThurston.Shifts
open HaefligerThurston.Summation HaefligerThurston.Slots
open Filter Metric Set
open scoped commutatorElement

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Columns (a : ℕ → ℕ → Diff E) (m : ℕ) (r : ℝ) :=
  ∀ k < m, Both wt (a k) ∧ ∀ i, Inside (a k i).val r

lemma bound_columns {a : ℕ → ℕ → Diff E} (h : ∀ k, Sequences (a k)) (m : ℕ) :
    ∃ r, Columns a m r := by
  induction m with
  | zero => exact ⟨0,fun k h => False.elim (by omega)⟩
  | succ m ih =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨s,hs⟩ := (h m).2
    refine ⟨max r s,fun k hk => ⟨(h k).1,fun i => ?_⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with e|rfl
    · exact ((hr k e).2 i).enlarge (le_max_left _ _)
    · exact (hs i).enlarge (le_max_right _ _)

def shifted (g : Diff E) (a : ℕ → ℕ → Diff E) (k i : ℕ) := g * a k i * g⁻¹

lemma Columns.shift [ProperSpace E] {a : ℕ → ℕ → Diff E} {m : ℕ} {r : ℝ}
    (h : Columns a m r) {g : Diff E}
    (hg : MapsTo (act g) (closedBall (0:E) r) (closedBall 0 1)) :
    Columns (shifted g a) m 1 := by
  intro k hk
  obtain ⟨d,b⟩ := h k hk
  refine ⟨d.conjugate wt_nn isClosed_univ convex_univ
    (fun _ p hp => False.elim (hp (mem_univ p))) (Controlled.const wt Set.univ g),?_⟩
  intro i
  apply Fixes.inside
  intro p hp
  exact (Inside.fixes (u:=a k i) (b i)).conj g
    (fun v => hp (by simpa only [act,smul_inv_smul] using hg v))

def rowProduct {G : Type} [Group G] (a b : ℕ → ℕ → G) (m i : ℕ) :=
  run (fun k => ⁅a k i,b k i⁆) m

lemma tail_product {G : Type} [Group G] (a b : ℕ → ℕ → G) (m : ℕ) :
    tail (rowProduct a b m) = run (fun k => ⁅tail (a k),tail (b k)⁆) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [run_succ,←ih];rfl

structure Initial (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) where
  a : ℕ → ℕ → Diff E
  b : ℕ → ℕ → Diff E
  supportA : Columns a m 1
  supportB : Columns b m 1
  closes : ∀ᶠ i in atTop, rowProduct a b m i = 1

lemma shifted_projection {D : Scale (Diff E)} (p : Preserved D)
    (g : Diff E) (a : ℕ → ℕ → Diff E) (k : ℕ)
    (z : D.K) (h : tail (a k) = z.val) : tail (shifted g a k) = (p.act g z).val := by
  rw [Preserved.act_value,←h]
  rfl

theorem lift_row (p : Preserved PlaneScale) (l : Word PlaneScale.K) (hl : val l = 1) :
    ∃ (g : PlaneGroup) (q : Initial Plane l.length),
      (∀ k < l.length, tail (q.a k) = (p.act g (entry l k).1).val) ∧
      (∀ k < l.length, tail (q.b k) = (p.act g (entry l k).2).val) := by
  choose a ha ea using fun k => PlaneScale.out (entry l k).1
  choose b hb eb using fun k => PlaneScale.out (entry l k).2
  obtain ⟨r,hr⟩ := bound_columns (fun k => scale_iff.mp (ha k)) l.length
  obtain ⟨s,hs⟩ := bound_columns (fun k => scale_iff.mp (hb k)) l.length
  obtain ⟨g,hg⟩ := compress (max r s) (V:=ball (0:Plane) 1)
    isOpen_ball ⟨0,mem_ball_self zero_lt_one⟩
  have hp := hg.mono_right ball_subset_closedBall
  have va (k : ℕ) := shifted_projection p g a k (entry l k).1 (congrArg Subtype.val (ea k)).symm
  have vb (k : ℕ) := shifted_projection p g b k (entry l k).2 (congrArg Subtype.val (eb k)).symm
  have he : tail (rowProduct (shifted g a) (shifted g b) l.length) =
      tail (fun _ => (1:PlaneGroup)) := by
    let α := PlaneScale.K.subtype.comp (p.act g).toMonoidHom
    have u : α (val l) = 1 := by rw [hl,map_one]
    rw [val_run,map_run] at u
    rw [tail_product]
    change _ = (1:Tail PlaneGroup)
    refine (run_congr (fun k _ => ?_)).trans u
    rw [va,vb,map_commutatorElement]
    rfl
  exact ⟨g,⟨shifted g a,shifted g b,hr.shift (hp.mono_left
    (closedBall_subset_closedBall (le_max_left _ _))),hs.shift (hp.mono_left
    (closedBall_subset_closedBall (le_max_right _ _))),tail_eq.mp he⟩,
    fun k _ => va k,fun k _ => vb k⟩

end HaefligerThurston.Rapid
