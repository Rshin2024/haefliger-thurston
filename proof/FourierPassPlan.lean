import FourierPassPair
/-!
# Selecting the lower-to-higher derivative demands before running the passes
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Pass
open Smooth Prefix Prefix.Phase Prefix.Torus AffinePlot.Sheets Real Filter
open scoped ContDiff Topology

variable {ι : Type} [Fintype ι] {q p n i j k l s m P Q L d r r₀ : ℕ}
  {b : Phase.Frame ι} {T t H A B C ε δ : ℝ} {g h : Lifts ι}
  {f : Torus.Field ι} {M K : ℕ→ℝ}

variable [DecidableEq ι] {S : TorusJets.Schedule b q}

def depth (q s : ℕ) := q-(s+1)

def base (S : TorusJets.Schedule b q) : ℕ→ℕ
  | 0 => 4
  | s+1 => (base S s + 3)*input S + 4

def amp (S : TorusJets.Schedule b q) (s : ℕ) := base S s+3

def entry (S : TorusJets.Schedule b q) (s : ℕ) := amp S s*input S

lemma input_ge (S : TorusJets.Schedule b q) : 1≤ input S := by unfold input;omega

lemma base_next (S : TorusJets.Schedule b q) (s : ℕ) :
    base S (s+1) = entry S s + 4 := rfl

lemma through (S : TorusJets.Schedule b q) (s : ℕ) : amp S s ≤ entry S s :=
  Nat.le_mul_of_pos_right _ (input_ge S)

lemma base_mono (S : TorusJets.Schedule b q) : Monotone (base S) :=
  monotone_nat_of_le_succ fun s => (Nat.le_add_right _ _).trans
    ((through S s).trans (Nat.le_add_right _ _))

lemma base_ge (S : TorusJets.Schedule b q) (s : ℕ) : 4≤base S s :=
  base_mono S (Nat.zero_le _)

lemma entry_ge (S : TorusJets.Schedule b q) (s : ℕ) : 1≤entry S s :=
  (by unfold amp;omega : 1≤amp S s).trans (through S s)

structure Demand where
  low : ℕ
  fine : ℕ

def middle (S : TorusJets.Schedule b q) (s : ℕ) (d : Demand) :=
  order d.low (base S s)

structure Part (S : TorusJets.Schedule b q) (s : ℕ) (d : Demand) where
  N : ℕ
  hN : S.d 0 < N
  lists : (S.tower hN).Filled q
  k : ℕ
  Q : ℕ
  C : ℕ
  rmin : ℕ
  K : ℕ→ℝ
  δ : ℝ
  one : ∀ r, 1≤K r
  pos : 0<δ
  valid : ∀ (σ : ℝ), 0 < σ → σ ≤ 1 → σ ≤ δ →
    ∀ (r₀ : ℕ), rmin ≤ r₀ → ∀ (M : ℕ→ℝ), (∀ r, 1≤M r) →
    ∃ read : ∀ j, Prelim.Read (S.tower hN) (Actual ι) j,
    let A := cloud ι k (σ^input S) r₀ M
    let B := cloud ι (middle S s d) σ r₀ (high K C σ M)
    Prelim.Tests lists (read (depth q s+1)) (read (depth q s))
      A B (precise A k (σ^Q)) (pairs B (σ^d.fine))

lemma parts (hq : 0<q) (h : Readout S) (s : ℕ) (d : Demand) :
    Nonempty (Part S s d) := by
  obtain ⟨N,hN,L,k,Q,C,r,K,δ,e,p,t⟩ :=
    h (depth q s) (by unfold depth;omega) (middle S s d) d.fine
  exact ⟨N,hN,L,k,Q,C,r,K,δ,e,p,t⟩

namespace Part
variable {d : Demand} (a : Part S s d)

def error := amp S s*a.Q
def height := max (order a.k (entry S s)) (order a.k a.error)
def next : Demand := ⟨max (d.low+1) a.height,max d.fine (a.error+3)⟩

lemma more : d.low ≤ a.next.low := (Nat.le_succ _).trans (le_max_left _ _)
lemma more_fine : d.fine ≤ a.next.fine := le_max_left _ _
lemma edge : a.error+2 ≤ a.next.fine := (by omega : a.error+2 ≤ a.error+3).trans (le_max_right _ _)
lemma higher : order a.k (entry S s) ≤ a.next.low :=
  (le_max_left _ _).trans (le_max_right _ _)
lemma enough : order a.k a.error ≤ a.next.low :=
  (le_max_right _ _).trans (le_max_right _ _)
lemma covers : a.k ≤ a.next.low :=
  ((Nat.le_succ _).trans (order_ge _ _)).trans a.higher

end Part

structure Route (S : TorusJets.Schedule b q) (P : ℕ) where
  asks : ℕ → Demand
  part : ∀ s, Part S s (asks s)
  first : asks 0 = ⟨1,P⟩
  next : ∀ s, asks (s+1)=(part s).next

def route (hq : 0<q) (h : Readout S) (P : ℕ) : Route S P := by
  let p := fun s d => (parts hq h s d).some
  let u := Nat.rec (motive:=fun _ => Demand) ⟨1,P⟩ (fun s d => (p s d).next)
  exact ⟨u,fun s => p s (u s),rfl,fun _ => rfl⟩

namespace Route
variable (u : Route S P)

def deck : Prelim.Deck b q where
  stages := S
  N i := (u.part i).N
  large i := (u.part i).hN
  lists i := (u.part i).lists

lemma more (s : ℕ) : (u.asks s).low ≤ (u.asks (s+1)).low := by
  rw [u.next];exact (u.part s).more

lemma low (s : ℕ) : 1 ≤ (u.asks s).low := by
  have e := monotone_nat_of_le_succ u.more (Nat.zero_le s)
  rwa [u.first] at e

end Route

end HaefligerThurston.Fourier.Tower.Pass
