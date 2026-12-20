import EvaluationPostLabels
/-!
# All identities on one actual pair after smoothing
-/
noncomputable section
namespace HaefligerThurston.Post
open Rapid Smooth Width Evaluation Filter Hopf Summation Evaluation.Slots
variable {ι X Y : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {s₀ s t : ℝ} {N : ℕ} {hs : 0 < s₀} {h : s₀ < s} {k : s < t} {hN : 4 < N}

structure Tagged (P : Rewrite.Plan X Y) (N : ℕ) (x : Family ι)
    (a b c : X → Family ι) (d : Y → Family ι) : Prop where
  original : Ordinary x
  first : ∀ i, Ordinary (a i)
  second : ∀ i, Ordinary (b i)
  product : ∀ i, Ordinary (c i)
  pair : ∀ j, Ordinary (d j)
  recovery : Tiny N ((val (P.S a))⁻¹ * x)
  call : P.Call (Tiny N) a b c d

namespace Tagged
variable (P : Device (Space ι)) (he : t ≤ 1)

def single (he : s ≤ 1) (N : ℕ) (U : Vec ι (Two ι)) :=
  Letters.raw (letter he N U)
def binary (he : t ≤ 1) (N : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] :=
  Letters.raw (Slots.pair he N (firstArg ι) (nextArg ι))

omit [Nonempty ι] in
lemma single_raw (he : s ≤ 1) (N : ℕ) (U : Vec ι (Two ι)) (i : Single ι s N) :
    Raw (single he N U i) :=
  raw_letter _ (Nat.succ_pos _) (bch1 N) (unaryLaw _ _ _) i

omit [Nonempty ι] in
lemma binary_raw (hN : 4 < N) (i : Pair ι t N) :
    Raw (binary he N ι i) :=
  raw_letter _ (by omega) (bch N) (binaryLaw _ _ _) i

omit [Nonempty ι] in
lemma matched {s : ℝ} (hs : s ≤ 1) (hN : 4 < N) (U : Vec ι (Two ι))
    {x : Single ι s N} {y : Pair ι t N}
    (e : Error N
      (actual ((Slots.pair he N (firstArg ι) (nextArg ι)).render (existence ι) y))
      (actual ((letter hs N U).render (existence ι) x))) :
    Same N (binary he N ι y) (single hs N U x) :=
  Same.of_gap (by omega) (binary_raw he hN y).low
    (gap_of_error e (Letters.raw_values _ _) (Letters.raw_values _ _))

theorem build (T : Slots.Template ι hs h k hN) :
    Tagged T.plan N (Post.original ι false)
      (Post.smooth P N ∘ single (k.le.trans he) N (firstArg ι))
      (Post.smooth P N ∘ single (k.le.trans he) N (nextArg ι))
      (Post.smooth P N ∘ single (k.le.trans he) N (productArg ι))
      (Post.smooth P N ∘ binary he N ι) := by
  have hn : 0 < N := by omega
  have hh := k.le.trans he
  obtain ⟨h₁,_,_,h₄,_,h₅,h₆,h₇⟩ := T.verified he
  have ea := single_raw hh N (firstArg ι)
  have eb := single_raw hh N (nextArg ι)
  have ec := single_raw hh N (productArg ι)
  have ed := binary_raw (ι:=ι) he hN
  refine ⟨ordinary_original _ _,fun i => (ea i).post P N,fun i => (eb i).post P N,
    fun i => (ec i).post P N,fun i => (ed i).post P N,?_,?_⟩
  · apply post_recover P hn ea T.u _ (ordinary_original ι false).inside
    apply Same.of_gap hn (Decay.word (fun i => (ea i).low) _)
    have e : Error N _ _ := ⟨h₁.2.agree.weaken (Nat.le_succ _),h₁.2.left,h₁.2.right⟩
    exact gap_of_error e (Letters.word_values _ _) (original_values ι false)
  · constructor
    · intro i
      exact post_same P hn (ed _) (ea i) (matched he hh hN (firstArg ι) (h₅ i))
    · intro i
      exact post_same P hn (ed _) (eb i) (matched he hh hN (nextArg ι) (h₆ i))
    · intro i
      exact post_same P hn (ed _) (ec i) (matched he hh hN (productArg ι) (h₇ i))
    · intro e hm
      exact post_rel P hn ed _ (raw_low (h₄.2 e hm) (Letters.word_values _ _))

end Tagged
end HaefligerThurston.Post
