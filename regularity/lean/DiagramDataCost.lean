import DiagramRates

/-! Lift controlled cycles and links with one common level bound. -/
noncomputable section
namespace HaefligerThurston.Diagram
open Wall Wall.Pool Wall.Tuples Wall.Tuples.Bridge
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {I J G A : Type} [Group G] [Monoid A] {π : G →* A}
    {s : Style π} {C : Cluster G} {h : I → ℕ} {l : J → ℕ}
    {p M k m n r : ℕ} {S : Set I} {T : Set J} {x : Tensor.Col I G}
    {u : Matrix (Wall.Tuples.shape G) h} {v : Matrix (Wall.Tuples.shape G) l}


structure Data (C : Cluster G) (S : Set I) (h : I → ℕ) (M n : ℕ)
    (x : Tensor.Col I G) : Prop where
  tagged : Occurs C S x
  width : Terms entry M x
  grade : x ∈ graded (Wall.Tuples.shape G) h n

namespace Data
variable (g : Data C S h M n x)

lemma packet (a : Measured C S p M u) (e : n ≤ p+1) (g : Data C S h M n x) :
    (C.pool (poly M)).packet a.labels (p+1) x := by
  have t := fits_input a.bounded g.grade e g.width le_rfl g.tagged 0
  rwa [zero_add] at t

end Data

namespace Control
variable (c : Control s C) (a : Measured C S p M u) (b : Measured C T p M v)
    {f : Arrow u v} {y z : Tensor.Col J G}
include a

lemma result_cycle (e : n ≤ p) (g : Data C S h M n x) :
    c.result S M p (liftZ s u n x) :=
  c.output a (by dsimp only [diagramRate];omega)
    ((c.cover _).cycle (c.rows a) (Data.packet a (e.trans (Nat.le_succ _)) g) e)

include b in
lemma result_link (e : n ≤ p) (d : Seen C S T M f)
    (g : Data C S h M n x) (w : Data C T l M n y) (q : Data C T l M (n+1) z) :
    c.result T M p (liftB s f n x y z) :=
  c.output b (by dsimp only [diagramRate];omega)
    ((c.cover _).link (c.rows a) (c.rows b) (c.maps a b d)
      (Data.packet a (e.trans (Nat.le_succ _)) g)
      (Data.packet b (e.trans (Nat.le_succ _)) w)
      (show (C.pool (poly M)).packet b.labels (p+1) (-z) from
        Terms.neg (Data.packet b (Nat.succ_le_succ e) q)) e)

end Control
end HaefligerThurston.Diagram
