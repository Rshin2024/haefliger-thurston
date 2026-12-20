import Orbit.BBase

/-! # The ordered cup of right increments -/
noncomputable section
namespace HTOrbit.B
variable {d : Shape} {G : Type} [Group G] {m : ℕ}

def Detect (F : I d → G) (flatG : G → Prop) : Prop :=
  ∃ ω : (I d → G) → ℝ,
    (∀ b : Fin (d.p+1) → G, ∑ j : Fin (d.p+2), (-1:ℝ)^j.val * ω (M.face j b) = 0) ∧
    (∀ σ : Equiv.Perm (I d), ω (F ∘ σ) = if σ = 1 then 1 else 0) ∧
    ∀ b, (∃ i, flatG (b i)) → ω b = 0

def suffix (b : Fin m → G) (a : ℕ) : G :=
  if h : a < m then b ⟨a,h⟩ * suffix b (a+1) else 1
termination_by m-a
decreasing_by omega

theorem transport_zero (A : Matrix d) : transport A 0 = 0 := by
  funext i
  simp [transport,pull]

namespace Test
variable {F : I d → G} {flatG : G → Prop} (T : Test (d:=d) F flatG)

def term (b : I d → G) (x : T.Q) : ℝ :=
  detCup (d:=d) (fun i => T.W (suffix b i.val) i x - T.W (suffix b (i.val+1)) i x)

def cup (b : I d → G) : ℝ :=
  ∑' x, T.term b x

end Test
end HTOrbit.B

