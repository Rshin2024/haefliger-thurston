import FourierRoundClosure
import FourierInitialAll
/-!
# The finite prescribed pairs needed from the old differential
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

open Wall.Tuples.Paired
open scoped Classical

def rowPairs (X : Matrix (shape (Actual ι)) h) (A : Finset I) :=
  A.biUnion fun i => (pack (X.row i)).support.biUnion fun t =>
    t.2.val.toFinset ×ˢ t.2.val.toFinset

variable {A : Finset I}

lemma row_member : (a,b) ∈ rowPairs X A ↔
    ∃ i∈A, ∃ t ∈ (pack (X.row i)).support, a∈t.2.val ∧ b∈t.2.val := by
  simp only [rowPairs,Finset.mem_biUnion,Finset.mem_product,List.mem_toFinset]

lemma Data.contains (u : Data X (↑A) Z g C p L δ) : Net.Contains X ↑A (rowPairs X A) :=
  ⟨u.closed,fun i hi t ht _ ha _ hb => row_member.mpr ⟨i,hi,t,ht,ha,hb⟩⟩

lemma pair_count (u : Data X F Z g C p L δ) (e : ↑A ⊆ F) :
    (rowPairs X A).card ≤ A.card*(L*(p+1)^2) := by
  apply size_union
  intro i hi
  have h := u.low i (e hi)
  have m := support_width (u.width i (e hi)) (fun _ h => h)
  apply le_trans _ (Nat.mul_le_mul_right _ m)
  apply size_union
  intro t ht
  have d := full_mem (full_grade (X.homogeneous i)) ht
  have a := (List.toFinset_card_le (l:=t.2.val)).trans (by omega : t.2.val.length ≤ p+1)
  rw [Finset.card_product,sq]
  exact Nat.mul_le_mul a a

variable [DecidableEq ι] {H : Radius} {w₀ : Schedule ι H n} {z : Mix.Profile}
    {t : Bootstrap.Parameters} {T : Bootstrap.Tower t} {ok : T.Ready m} {θ α : ℝ}
    {e : t.ε≤θ} {v₀ : Mix.Permit (schedule n ok e ∅) U z P D p}

lemma Data.pairs (u : Data X F Z g C p L δ) (e : ↑A ⊆ F) (ha : actors X F ⊆ U)
    {ε : ℝ} (hδ : δ≤ε) (a b : Actual ι) (p : (a,b)∈rowPairs X A) :
    Initial.Strong w₀ U 0 1 ε a b := by
  obtain ⟨i,hi,t,ht,hx,hy⟩ := row_member.mp p
  have head (g) (hg : g∈t.2.val) : Mix.Entry w₀ U 0 1 g := by
    have e₁ : Mix.Letter w₀ U 0 (Mix.pick g) :=
      .inl (ha ⟨i,e hi,t,ht,g,hg,rfl⟩)
    exact ⟨u.projects _ (e hi) t ht g hg,e₁.word le_rfl⟩
  exact ⟨head _ hx,head _ hy,(u.low_actor (e hi) ht hx hy).mono hδ⟩

end HaefligerThurston.Fourier.Tower.Round
