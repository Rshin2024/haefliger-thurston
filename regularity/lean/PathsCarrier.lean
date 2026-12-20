import PathsOutputPacket
import AssemblyMatching

/-!
# The horizontal carrier closed under every event

Take all nonzero input slots and the prescribed root, then close
under the directed normalized columns. The depth bound follows from
the old grading. Thus horizontal reduction can be performed on a
fixed carrier chosen before any vertical primitives.
-/

noncomputable section
namespace HaefligerThurston.Paths.Run
open Fourier Fourier.Tower Smooth Sheets Assembly
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {ν : J} {t m a n : ℕ} {R : Gauge.Rates}
  {x : Normal (Actual ι)} (Z : Run τ L ν t R m a x)

def descendants : ℕ → Z.Key → Finset Z.Key
  | 0,q => {q}
  | n+1,q => insert q ((Z.events q).support.biUnion fun e => descendants n e.1)

def Active (q : Z.Key) : Prop := q=Z.start ∨ Z.value q≠0

def carrier : Set Z.Key := {u | ∃ q, Z.Active q ∧ u∈Z.descendants (Q.d+1) q}

def touch (q : Z.Key) (p : Pos.Address) := p∈q.1

def branch (ι : Type) [Fintype ι] (p : ℕ) := (1+price ι p)^(p+1)

lemma includes (n : ℕ) (q : Z.Key) : q∈Z.descendants n q := by
  cases n <;> simp [descendants]

variable {Z} {q u v : Z.Key} {k : Manual.Symbol ι}

lemma Active.eligible (a : Z.Active q) : Z.Eligible q := by
  rcases a with rfl|b
  · exact Z.start_eligible
  exact Slot.eligible ⟨Z.level q,q,(Z.lift.used_iff _ _).mpr b⟩

lemma Active.inside (a : Z.Active q) : q∈Z.carrier := ⟨_,a,Z.includes _ _⟩
lemma root_inside (Z : Run τ L ν t R m a x) : Z.start∈Z.carrier := Active.inside (.inl rfl)

lemma descendant (e : Z.Eligible q) (h : u∈Z.descendants n q) :
    Z.Eligible u ∧ u.1.Sublist q.1 ∧ Near (n*Q.d) (Z.level q) (Z.level u) := by
  induction n generalizing q with
  | zero =>
    rw [descendants,Finset.mem_singleton] at h
    subst u;exact ⟨e,List.Sublist.refl _,Near.self _ _⟩
  | succ n ih =>
    rw [descendants,Finset.mem_insert,Finset.mem_biUnion] at h
    rcases h with rfl|⟨⟨v,k⟩,g,h⟩
    · exact ⟨e,List.Sublist.refl _,Near.self _ _⟩
    obtain ⟨b,c,l⟩ := ih (e.next g) h
    rw [Nat.succ_mul,add_comm]
    exact ⟨b,c.trans (e.retained g),(e.near g).join l⟩

lemma closed_descendant (e : Z.Eligible q) (t : Z.height q≤n)
    (h : u∈Z.descendants n q) (a : (v,k)∈(Z.events u).support) :
    v∈Z.descendants n q := by
  induction n generalizing q with
  | zero =>
    rw [descendants,Finset.mem_singleton] at h
    subst u
    have d := (e.moves a).2.2.2
    omega
  | succ n ih =>
    rw [descendants,Finset.mem_insert,Finset.mem_biUnion] at h ⊢
    right
    rcases h with rfl|⟨⟨j,x⟩,g,h⟩
    · exact ⟨(v,k),a,Z.includes _ _⟩
    have w := (e.moves g).2.2.2
    exact ⟨(j,x),g,ih (e.next g) (by change Z.height j ≤ n;omega) h⟩

lemma member_eligible (h : q∈Z.carrier) : Z.Eligible q := by
  obtain ⟨u,b,g⟩ := h
  exact (descendant b.eligible g).1

lemma closed (h : q∈Z.carrier) (e : (u,k)∈(Z.events q).support) : u∈Z.carrier := by
  obtain ⟨v,b,g⟩ := h
  exact ⟨v,b,closed_descendant b.eligible b.eligible.bound g e⟩

lemma descendants_count (e : Z.Eligible q) (n : ℕ) :
    (Z.descendants n q).card ≤ (1+price ι Q.d)^n := by
  induction n generalizing q with
  | zero => simp [descendants]
  | succ n ih =>
    let f := fun v : Z.Key × Manual.Symbol ι => Z.descendants n v.1
    rw [descendants,pow_succ',add_mul,one_mul,add_comm]
    apply (Finset.card_insert_le _ _).trans
    apply Nat.add_le_add _ (Nat.one_le_pow _ _ (Nat.le_add_right _ _))
    calc
      _ ≤ ∑ v ∈ (Z.events q).support, (f v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ (Z.events q).support, (1+price ι Q.d)^n :=
        Finset.sum_le_sum fun ⟨j,k⟩ g => ih (e.next g)
      _ ≤ _ := by rw [Finset.sum_const,smul_eq_mul];exact Nat.mul_le_mul_right _ e.count

lemma closes_matrix (Z : Run τ L ν t R m a x) : Closed Z.matrix (· ∈ Z.carrier) := by
  intro q a u h
  have d : (Manual.letters ι).coord (Z.matrix.row q u) ≠ 0 := by
    intro e
    apply Finsupp.mem_support_iff.mp h
    rw [← (Manual.letters ι).unpack (Z.matrix.row q u)]
    unfold Alphabet.lift
    rw [AddMonoidHom.comp_apply,e,map_zero]
  obtain ⟨k,g⟩ := Finsupp.support_nonempty_iff.mpr d
  exact closed a (Events.labels_mem.mpr g)

end HaefligerThurston.Paths.Run
