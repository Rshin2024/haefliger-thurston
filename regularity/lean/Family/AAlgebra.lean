import Family.AInterface
import Family.CGroup

/-! A pair of vector-valued right cocycles gives a real two-cocycle.
It suffices to know their action preserves inner products of differences. -/
noncomputable section
namespace HTFamily.A

variable {d : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Values (d : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  v : Fin 2 → Maps d → H
  zero : ∀ i {a}, uniformD a → flat (forms a) → v i a = 0
  same : ∀ i {a b}, uniformD a → uniformD b → flat (forms a - forms b) → v i a = v i b
  disjoint : ∀ i {a b}, uniformD a → uniformD b →
    (∀ n x, a n x = x ∨ b n x = x) → v i (a*b) = v i a + v i b
  invariant : ∀ i j {a b h}, uniformD a → uniformD b → uniformD h →
    inner ℝ (v i (a*h) - v i h) (v j (b*h) - v j h) =
      inner ℝ (v i a) (v j b)

namespace Values
variable (P : Values d H) {a b f g : Maps d}

/-- Oriented contraction of the two components. -/
def B (a b : Maps d) := inner ℝ (P.v 0 a) (P.v 1 b) - inner ℝ (P.v 1 a) (P.v 0 b)

def cup (a b : Maps d) := P.B (a*b) b

lemma skew (a b : Maps d) : P.B a b = - P.B b a := by
  rw [B, B, real_inner_comm (P.v 1 b), real_inner_comm (P.v 0 b), neg_sub]

lemma self (a : Maps d) : P.B a a = 0 := by
  rw [B, real_inner_comm, sub_self]

lemma add_left (ha : uniformD a) (hb : uniformD b)
    (h : ∀ n x, a n x = x ∨ b n x = x) (x : Maps d) :
    P.B (a*b) x = P.B a x + P.B b x := by
  rw [B, B, B, P.disjoint 0 ha hb h, P.disjoint 1 ha hb h,
    inner_add_left, inner_add_left]
  ring

lemma kill (a b : Maps d) (_ : uniformD a) (hb : uniformD b) (hf : flat (forms b)) :
    P.cup a b = 0 := by
  rw [cup, B, P.zero 0 hb hf, P.zero 1 hb hf,
    inner_zero_right, inner_zero_right, sub_self]

lemma shifted {x : Maps d} (ha : uniformD a) (hb : uniformD b) (hx : uniformD x) :
    P.B (a*x) (b*x) = P.B a b + P.B (a*x) x - P.B (b*x) x := by
  have H := congrArg₂ (· - ·) (P.invariant 0 1 ha hb hx) (P.invariant 1 0 ha hb hx)
  have hs := P.self x
  have he := P.skew x (b*x)
  simp only [inner_sub_left, inner_sub_right, B] at H hs he ⊢
  linarith

lemma cocycle [NeZero d] : CCocycle P.cup := by
  intro f g h hf hg hh
  unfold cup
  rw [← mul_assoc, P.shifted (hf.mul hg) hg hh]
  ring

lemma detects (ha : uniformD a) (hb : uniformD b) (hf : uniformD f) (hg : uniformD g)
    (h : ∀ n x, a n x = x ∨ b n x = x) (hx : flat (forms a - forms f))
    (hy : flat (forms b - forms g)) (hp : 0 < P.B f g) : P.cup a b ≠ P.cup b a := by
  have he : P.B a b = P.B f g := by
    rw [B, B, P.same 0 ha hf hx, P.same 1 ha hf hx, P.same 0 hb hg hy, P.same 1 hb hg hy]
  rw [cup, cup, P.add_left ha hb h, P.add_left hb ha (fun n x => (h n x).symm),
    P.self, P.self, P.skew b a, he]
  linarith

end Values
end HTFamily.A
