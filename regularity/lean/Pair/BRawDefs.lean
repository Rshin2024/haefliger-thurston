import Pair.BBase
import Pair.QDefs
import Pair.VInterface

/-! # Scalar test values on all representatives of a measured orbit -/
noncomputable section
namespace HTPair.B

variable {G : Type} [Group G]

structure RawTest (s : HTOrbit.V.Space G) (x : s.X) (F : Fin 2 → G)
    (flatG : G → Prop) (W : G × Fin 2 → G → ℝ) : Prop where
  bound : ∀ j, ∃ c : ℝ, ∀ D : Finset G, s.ValidFin x D → (∑ a ∈ D, (W j a)^2) ≤ c
  tied : ∀ j a b, s.tie x a b → W j a = W j b
  law : ∀ g h i u, W (g*h,i) u = W (h,i) u + W (g,i) (h*u)
  zero : ∀ g, flatG g → ∀ i u, W (g,i) u = 0
  miss : ∀ i j, i ≠ j → ∀ u, W (F i,j) u = 0
  equal : ∀ u, W (F 0,0) u = W (F 1,1) u
  pos : 0 < W (F 0,0) 1

variable {d : Shape} {P : Dynamics d G} {F : Fin d.p → G} {flatG : G → Prop}
  (D : Coeffs P F flatG)

def raw (j : G × Fin d.p) (u : G) (y : P.Y) (q : Freq d) (b : G) : ℝ :=
  P.weight u y q * D.Kraw j (P.lift u (P.point (y,q))) (b * u⁻¹)


structure LawsAt (y : P.Y) (q : Freq d) : Prop where
  tied : ∀ g i a b, P.tie y a b → D.V g i y a q = D.V g i y b q
  law : ∀ g h i a, D.V (g*h) i y a q =
    D.V h i y a q + D.V g i (P.T h y) (a*h⁻¹) q
  zero : ∀ g, flatG g → ∀ i a, D.V g i y a q = 0
  hit : ∀ i j a, i = j → P.tie y a 1 → D.V (F i) j y a q = P.b y
  miss : ∀ i j a, ¬ (i = j ∧ P.tie y a 1) → D.V (F i) j y a q = 0

structure GoodAt (y : P.Y) (q : Freq d) : Prop where
  rows : ∀ j u a, D.K j (P.lift u (P.point (y,q))) a =
    D.Kraw j (P.lift u (P.point (y,q))) a
  test : ∀ u b (h : P.cov b y q.val ∈ window d),
    LawsAt D (P.T u y) ⟨P.cov b y q.val,h⟩

end HTPair.B

