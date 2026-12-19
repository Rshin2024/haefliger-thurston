import FourierRoundNormalizeStep
/-!
# Finite pruning of paired output with a distinguished retained set
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Round
open Finsupp hiding some
open Wall Wall.Tuples Wall.Tuples.Bridge
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall.Tuples.Tensor Wall.Tuples.Relative
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets

variable {ι I J : Type} [Fintype ι] {D C k n m p r v ν L : ℕ}
  {s i : I} {j : J} {h : I → ℕ} {l : J → ℕ}
  {x : Col I (Actual ι)} {w : Col (I × J) (Actual ι)} {a b : Actual ι}
  {S : Scale.Tags I} {V : Scale.Tags J} {F : Set I} {P : Wall.Price}
  {X : Matrix (shape (Actual ι)) h} {Y : Matrix (shape (Actual ι)) l}
  {Z : ℕ → Set (Lifts ι)} {U : Set (Lifts ι)} {δ : ℝ}
  {g : Age.Grades h ν}

open Wall.Tuples.Paired Real
open scoped Classical
variable {d q M : ℕ} {t : Bootstrap.Parameters} {T : Bootstrap.Tower t}
    {b : Col I (Actual ι)} {E : Extension X l} {F' : Set (I × J)}

lemma Result.trim (u : Result T m X F Z g C p L)
    {A : Set I} (e : A ⊆ F) (v : Closed X A) :
    Result T m X A Z g C p L := by
  refine ⟨u.data.narrow e v,?_⟩
  rintro f (⟨i,h,hf⟩|⟨i,h,hf⟩)
  · exact u.high f (Or.inl ⟨i,e h,hf⟩)
  · exact u.high f (Or.inr ⟨i,e h,hf⟩)

def retainSet (X : Matrix (shape (Actual ι)) h) (p : ℕ)
    (x : Col I (Actual ι)) (A : Finset I) := reach X p (support x ∪ A)

lemma Result.retain (u : Result T m X F Z g C p L)
    {A : Finset I} (e : ↑A ⊆ F) (s : ↑(support x) ⊆ F) (w : (support x).card ≤ M) :
    let G := retainSet X p x A
    support x ⊆ G ∧ A ⊆ G ∧ ↑G ⊆ F ∧ G.card ≤ (M+A.card)*(1+L)^p ∧
      Result T m X (↑G) Z g C p L := by
  have a : ↑(support x ∪ A : Finset I) ⊆ F :=
    fun _ h => (Finset.mem_union.mp h).elim (fun t => s t) (fun t => e t)
  obtain ⟨b,c,d,v⟩ := prune u.data a
  have h := (Finset.card_union_le (support x) A).trans (Nat.add_le_add_right w _)
  exact ⟨Finset.Subset.trans Finset.subset_union_left b,
    Finset.Subset.trans Finset.subset_union_right b,c,d.trans (Nat.mul_le_mul_right _ h),
    u.trim c v.closed⟩

theorem Pair.finite {g' : Age.Grades (ht h l) ν}
    (a : Pair T m E F F' d M x w b)
    (u : Result T m E.matrix F' Z g' C p L)
    {A : Finset (I×J)} (e : ↑A ⊆ F') :
    let G := retainSet E.matrix p w A
    A ⊆ G ∧ ↑G ⊆ F' ∧ G.card ≤ (M+A.card)*(1+L)^p ∧
      Result T m E.matrix (↑G) Z g' C p L ∧
      Pair T m E F (↑G) d M x w b := by
  obtain ⟨s,r⟩ := a.new.support
  obtain ⟨y,ha,hf,hg,v⟩ := u.retain e s r
  exact ⟨ha,hf,hg,v,a.trim (fun _ h => y h)⟩

lemma Pair.localize (a : Pair T m E F F' d M x w b)
    {α : ℝ} (e : α*t.κ+1 ≤ t.N) :
    (∀ f ∈ Age.entries w ∪ Age.ratios w, torusGauge f 1 ≤ exp (-α*T.T (m+1))) ∧
    (∀ f ∈ Age.entries b ∪ Age.ratios b, torusGauge f 1 ≤ exp (-T.T m/3)) ∧
    (∀ f ∈ (Age.entries w ∪ Age.ratios w) ∪ (Age.entries b ∪ Age.ratios b),
      ∀ r, t.r₀ ≤ r → torusGauge f r ≤ T.upper m r) := by
  exact ⟨fun f h => (h.elim (a.new.low f) (a.new.bounds.low f)).trans (carry T m e),
    fun f h => h.elim (a.link.low f) (a.link.bounds.low f),
    fun f h => h.elim (a.new.high f) (a.link.high f)⟩

end HaefligerThurston.Fourier.Tower.Round
