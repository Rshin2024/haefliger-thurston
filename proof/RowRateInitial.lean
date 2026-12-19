import RowRateGrowth
import RowsAssembly

/-!
# Seeds for the actual initial germ relator

A finite sum controls both slots of every initial pair. Replace only
the finitely many unclosed or over-large rows by equal-width blanks.
The surviving family retains rapid bounds in every fixed order.
-/

noncomputable section
namespace HaefligerThurston.RowRate
open HaefligerThurston.Summation HaefligerThurston.Assembly HaefligerThurston.Rapid
open Filter Real
variable {u : ℕ → ℝ} {C c : ℝ} {n : ℕ}

open HaefligerThurston.Hopf.Rewrite

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
  (q : Rapid.Initial E m)

def original (ν : ℕ) : Word (Diff E) :=
  List.ofFn (fun j : Fin m => (q.a j ν,q.b j ν))

lemma original_length (ν : ℕ) : (original q ν).length = m := List.length_ofFn

lemma original_entry (ν j : ℕ) (hj : j < m) : entry (original q ν) j = (q.a j ν,q.b j ν) := by
  simp [entry,original,hj]

lemma original_val (ν : ℕ) : val (original q ν) = rowProduct q.a q.b m ν := by
  rw [val_run, original_length]
  exact run_congr (fun j hj => by rw [original_entry _ _ _ hj])

lemma blank_val (G : Type) [Group G] (m : ℕ) : val (Rows.zeros G m) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold Rows.zeros at *
    rw [List.replicate_succ,val,ih]
    simp [Rows.blank]

def major (s ν : ℕ) :=
  ∑ j : Fin m, (Rapid.gauge (q.a j ν) s + Rapid.gauge (q.b j ν) s)

variable [ProperSpace E]

lemma major_nn (s ν : ℕ) : 0 ≤ major q s ν :=
  Finset.sum_nonneg (fun _ _ => add_nonneg (gauge_nn _ _) (gauge_nn _ _))

theorem major_rapid (s : ℕ) : Rates.Rapid wt (major q s) := by
  apply rapid_finset Finset.univ (fun j : Fin m => fun ν =>
    Rapid.gauge (q.a j ν) s + Rapid.gauge (q.b j ν) s)
  intro j _
  exact rate_add (gauge_sub.mp (q.supportA j j.isLt).1.1 s)
    (gauge_sub.mp (q.supportB j j.isLt).1.1 s)

lemma major_controls (s ν : ℕ) :
    RowIn (fun g => Inside g.val 1 ∧ Rapid.gauge g s ≤ major q s ν) (original q ν) := by
  intro e he
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
  have l : Rapid.gauge (q.a i ν) s + Rapid.gauge (q.b i ν) s ≤ major q s ν :=
    Finset.single_le_sum (f:=fun j : Fin m => Rapid.gauge (q.a j ν) s + Rapid.gauge (q.b j ν) s)
      (fun _ _ => add_nonneg (gauge_nn ..) (gauge_nn ..)) (Finset.mem_univ i)
  exact ⟨⟨(q.supportA i i.isLt).2 _,(le_add_of_nonneg_right (gauge_nn ..)).trans l⟩,
    ⟨(q.supportB i i.isLt).2 _,(le_add_of_nonneg_left (gauge_nn ..)).trans l⟩⟩

lemma blanks_controls (s ν : ℕ) :
    RowIn (fun g => Inside g.val 1 ∧ Rapid.gauge g s ≤ major q s ν) (Rows.zeros (Diff E) m) := by
  intro e he
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp he
  have a : Inside (1 : Diff E).val 1 ∧ Rapid.gauge (1:Diff E) s ≤ major q s ν :=
    ⟨fun _ _ => rfl, by rw [gauge_one]; exact major_nn ..⟩
  exact ⟨a,a⟩

structure Start {m : ℕ} (q : Rapid.Initial E m) (c : ℝ) (s n : ℕ) where
  seed : ℕ → ℝ
  rows : ℕ → Word (Diff E)
  valid : Seed seed
  cap : ∀ ν, seed ν ≤ c
  initial : Rows.InitialRows q rows
  small : ∀ ν, RowIn (fun g => Inside g.val 1 ∧ Rapid.gauge g s ≤ seed ν ^ n) (rows ν)
  all : ∀ r ν, RowIn (fun g => Inside g.val 1 ∧ Rapid.gauge g r ≤ major q r ν) (rows ν)

theorem prepare (s : ℕ) (hc : 0 < c) (hn : n ≠ 0) : Nonempty (Start q c s n) := by
  classical
  obtain ⟨a,ha,hc',e⟩ := generate (major_rapid q s) (major_nn q s) hc hn
  let keep (ν : ℕ) := rowProduct q.a q.b m ν = 1 ∧ major q s ν ≤ a ν ^ n
  let v := fun ν => if keep ν then original q ν else Rows.zeros (Diff E) m
  refine ⟨⟨a,v,ha,hc',?_,?_,?_⟩⟩
  · refine ⟨?_,?_,?_⟩
    · intro ν
      dsimp [v]
      split
      · exact original_length q ν
      · exact Rows.zero_count _ _
    · intro ν
      dsimp [v]
      split
      · rename_i h
        exact (original_val q ν).trans h.1
      · exact blank_val _ _
    · filter_upwards [q.closes,e] with ν hv he j hj
      rw [show v ν = original q ν from ite_eq_left (show keep ν from ⟨hv,he⟩)]
      exact original_entry q ν j hj
  · intro ν
    dsimp [v]
    split
    · rename_i h
      intro p hp
      have u := major_controls q s ν p hp
      exact ⟨⟨u.1.1,u.1.2.trans h.2⟩,⟨u.2.1,u.2.2.trans h.2⟩⟩
    · intro p hp
      obtain ⟨_,rfl⟩ := List.mem_replicate.mp hp
      have h : Inside (1:Diff E).val 1 ∧ Rapid.gauge (1:Diff E) s ≤ a ν^n :=
        ⟨fun _ _ => rfl, by rw [gauge_one]; exact pow_nonneg (ha.pos ν).le _⟩
      exact ⟨h,h⟩
  · intro r ν
    dsimp [v]
    split
    · exact major_controls q r ν
    · exact blanks_controls q r ν

theorem prepare32 (s : ℕ) (hc : 0 < c) : Nonempty (Start q c s 32) :=
  prepare q s hc (by decide)

namespace Start
variable {q} {s : ℕ} (d : Start q c s n)

include d in
lemma uniform (r : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ν, RowIn (fun g => Rapid.gauge g r ≤ M) (d.rows ν) := by
  obtain ⟨M,hM,e⟩ := rate_bounded wt_nn (major_rapid q r)
  refine ⟨M,hM,fun ν p hp => ?_⟩
  have h := d.all r ν p hp
  exact ⟨h.1.2.trans (e _),h.2.2.trans (e _)⟩

end Start
end HaefligerThurston.RowRate
