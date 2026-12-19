import RowsPrefix
import RapidSelect
import RapidCriterion

/-! Turning estimates on all arguments used in a stage into admissible
arrays for the packing homomorphism. Only forward maps need estimates. -/
noncomputable section
namespace HaefligerThurston.Rows
open HaefligerThurston.Summation HaefligerThurston.Hopf.Rewrite
open HaefligerThurston.Rapid HaefligerThurston.Assembly
open Filter Real
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {B : Book} {m : ℕ} {D : Set E} {A : Row → Diff E → Prop}

structure Bounds (D : Set E) (A : Row → Diff E → Prop) : Prop where
  fix : ∀ i g, A i g → Fixes D g
  jets : ∀ n, ∃ a, Rates.Rapid bill a ∧ ∀ i g, A i g → gauge g n ≤ a i

def stageAt (B : Book) (m : ℕ) (i : Row) := (i.1,level B m i.2)
def room (B : Book) (m : ℕ) (i : Row) := span B m (level B m i.2)

lemma Bounds.array (h : Bounds D A) {x : Grid (Diff E)}
    (e : ∀ i j, x i j = 1 ∨ (j ≤ 2*room B m i ∧ A (stageAt B m i) (x i j))) :
    x ∈ arrays D := by
  refine ⟨Decays.both (gauge_sub.mpr ?_) clock_top,?_⟩
  · intro n
    obtain ⟨a,ha,q⟩ := h.jets n
    apply pull_back B m ha
    rintro ⟨ν,r,j⟩
    change gauge (x (ν,r) j) n ≤ 0 ∨ _
    rcases e (ν,r) j with l|⟨l,b⟩
    · exact .inl (by rw [l,gauge_one])
    · exact .inr ⟨l,q _ _ b⟩
  · rintro ⟨ν,r,j⟩
    change Fixes D (x (ν,r) j)
    rcases e (ν,r) j with l|⟨_,b⟩
    · rw [l];exact fun _ _ => rfl
    · exact h.fix _ _ b

lemma Bounds.rows (h : Bounds D A) {p : Row → Word (Diff E)}
    (a : ∀ i, Safe (A (stageAt B m i)) (room B m i) (p i))
    (v : ∀ i, val (p i) = 1) :
    (tabulate p).a ∈ arrays D ∧ (tabulate p).b ∈ arrays D ∧ (tabulate p).u ∈ arrays D := by
  have e (i : Row) (j : ℕ) : entry (p i) j = (1,1) ∨
      (j ≤ 2 * room B m i ∧ A (stageAt B m i) (entry (p i) j).1 ∧
        A (stageAt B m i) (entry (p i) j).2) := by
    by_cases k : (p i).length ≤ j
    · exact .inl (entry_beyond _ _ k)
    have v := (a i).1
    rcases entry_or_blank (p i) j with u|u
    · exact .inr ⟨by omega,(a i).2 _ u⟩
    · exact .inl u
  have X : (tabulate p).a ∈ arrays D := by
    apply h.array (B:=B) (m:=m)
    intro i j
    exact (e i j).imp (congrArg Prod.fst) (fun v => ⟨v.1,v.2.1⟩)
  have Y : (tabulate p).b ∈ arrays D := by
    apply h.array (B:=B) (m:=m)
    intro i j
    exact (e i j).imp (congrArg Prod.snd) (fun v => ⟨v.1,v.2.2⟩)
  exact ⟨X,Y,tab_prefix (Q:=rowsBound B m) X Y
    (fun i => (a i).1.trans (span_row B m i.2)) v⟩

lemma Bounds.station (h : Bounds D A) {s : Start} {x : Row → Diff E} {p : Row → Prop}
    (d : ∀ i, p i → s i ≤ 2 * room B m i)
    (u : ∀ i, p i → A (stageAt B m i) (x i)) :
    Summation.station s (fun i => if p i then x i else 1) ∈ arrays D := by
  apply h.array (B:=B) (m:=m)
  intro i j
  change (if j = s i then (if p i then x i else 1) else 1) = 1 ∨ _
  by_cases hi : j = s i
  · subst j
    by_cases k : p i
    · right
      refine ⟨d i k,?_⟩
      simpa [Summation.station,k] using u i k
    · exact .inl (by simp [k])
  · exact .inl (by simp [hi])

end HaefligerThurston.Rows
