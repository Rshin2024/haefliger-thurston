import FourierRoundPairs
/-!
# One uniform entry theorem for all prescribed normalizations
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

structure Presented (U : Set (Lifts ι)) (N : Net (Actual ι)) (ε ξ : ℝ) : Prop where
  actors : ∀ a∈N.points, a=1 ∨ ∃ g∈U, (torus ι).ρ g=a
  close : ∀ a∈N.points, Near ε (action (Mix.pick a)) id
  edges : ∀ a b, N.pairs a b → Near ξ (action (Mix.pick a)) (action (Mix.pick b))

variable [DecidableEq ι] {H : Radius} {w₀ : Schedule ι H n} {z : Mix.Profile}
    {t : Bootstrap.Parameters} {T : Bootstrap.Tower t} {ok : T.Ready m} {θ α : ℝ}
    {e : t.ε≤θ} {v₀ : Mix.Permit (schedule n ok e ∅) U z P D p}

variable {A : Finset I} {N : Net (Actual ι)} {ε ξ : ℝ}

lemma Presented.ready (net : Presented U N ε ξ) (y : Mix.Guard w₀ U z P D)
    (u : Data X F Z g C p L δ) (e : ↑A ⊆ F)
    (ha : Round.actors X F ⊆ U) (hd : δ≤ε) :
    Initial.Ready w₀ U 0 1 ε ξ N (rowPairs X A) := by
  have hu (a) (hx : a∈N.points) : Mix.Entry w₀ U 0 1 a := by
    rcases net.actors a hx with rfl|⟨g,hg,rfl⟩
    · exact Mix.Entry.one ..
    have t : Mix.Letter w₀ U 0 g := Or.inl hg
    exact (Mix.Entry.of_word (t.word le_rfl) (y.safe.mono (Nat.zero_le _) (z.one _)) rfl).1
  exact ⟨fun a h => ⟨hu a h,Mix.Entry.one ..,by rw [Mix.pick_one,action_one];exact net.close a h⟩,
    u.pairs e ha hd,fun a b f => ⟨hu _ (N.ends f).1,hu _ (N.ends f).2,net.edges a b f⟩⟩

theorem admission {q M M₀ depth : ℕ} {R W B : ℝ}
    (ok : T.Ready m) (e : t.ε≤θ)
    (y : Mix.Guard (schedule n ok e ∅) U z P D)
    (u : Data X (↑A) Z g C p L δ) (net : Presented U N ε ξ)
    (ha : Round.actors X (↑A) ⊆ U) (hd : δ≤ε)
    (hK : 4^depth ≤ z.len 0)
    (hε : ε≤R*Tower.scale T m^2) (hr : 9^depth*R≤exp (T.T m))
    (hξ : ξ≤Tower.scale T m^M)
    (hC : 2≤B*(2+M₀:ℝ)^q)
    (nc : (N.points.card:ℝ) ≤ B*(2+M₀:ℝ)^q)
    (ac : ((A.card*(L*(p+1)^2):ℕ):ℝ) ≤ B*(2+M₀:ℝ)^q)
    (hc : Initial.gain B depth ≤ exp (T.T m))
    (hl : log (2+(M₀:ℝ)) ≤ W*T.T m)
    (hn : 1+(Initial.width q depth:ℝ)*W+((n+2:ℕ):ℝ) ≤ M) :
    Net.Contains X ↑A (rowPairs X A) ∧
    ∀ i≤depth, Initial.Accepted y.scale (Initial.descend N (rowPairs X A) i) := by
  have g₀ := net.ready y u Set.Subset.rfl ha hd
  have b := (Nat.cast_le.mpr (pair_count u (A:=A) Set.Subset.rfl)).trans ac
  exact ⟨u.contains,Initial.all ok e y g₀ (Nat.zero_le _) (by simpa using hK : 4^depth*1≤_)
    hε hr hξ hC nc b hc hl hn⟩

end HaefligerThurston.Fourier.Tower.Round
