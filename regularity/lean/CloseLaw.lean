import CloseBar

/-! Every prescribed size of the filling yields a universal local
two-cocycle. -/
noncomputable section
namespace HaefligerThurston.CloseBar
open Rapid Filter Metric Set Finsupp groupHomology
open HaefligerThurston.Local.Integral (trivialRep)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {x y : Diff E} {ε : ℝ}

def inner (ε : ℝ) := min (ε/3) 1

lemma inner_small (hp : 0 < ε) : inner ε ≤ ε := (min_le_left _ _).trans (by linarith)
lemma inner_pos (hp : 0 < ε) : 0 < inner ε := lt_min (by linarith) zero_lt_one

lemma inner_product (hp : 0 < ε) (a : Rapid.gauge x 1 ≤ inner ε)
    (b : Rapid.gauge y 1 ≤ inner ε) : Rapid.gauge (x*y) 1 ≤ ε := by
  have h := ((gauge_size _ _).mono le_rfl a).mul
    ((gauge_size _ _).mono le_rfl b)
  apply (gauge_le h).trans
  rw [Nat.factorial_one,Nat.cast_one,one_mul,pow_one]
  have i : inner ε ≤ 1 := min_le_right _ _
  have j : inner ε ≤ ε/3 := min_le_left _ _
  nlinarith [inner_pos hp]

theorem law (hp : 0 < ε) : Nearby.Law (E:=E) (inner ε) (defect ε) := by
  refine ⟨inner_pos hp,fun x => by simp [defect],fun x => by simp [defect],?_⟩
  intro x y z u v w
  have a := u.trans (inner_small hp)
  have b := v.trans (inner_small hp)
  have c := w.trans (inner_small hp)
  rw [honest _ hp a b,honest _ hp (inner_product hp u v) c,
    honest _ hp b c,honest _ hp a (inner_product hp v w),sub_add_sub_comm,
    sub_add_sub_comm,tetra ε a b c]

def correction (ε : ℝ) (f : Diff E → Coeff ε E) : (Diff E →₀ ℤ) →ₗ[ℤ] Coeff ε E :=
  Finsupp.linearCombination ℤ (fun g => f g - face ε (1:Diff E) 1)

def test (ε : ℝ) (f : Diff E → Coeff ε E) : Two E →ₗ[ℤ] Coeff ε E :=
  q ε E + (correction ε f).comp (d₂₁ (trivialRep (Diff E))).hom

lemma test_generator (hp : 0 < ε) (f : Diff E → Coeff ε E)
    (a : Rapid.gauge x 1 ≤ ε) (b : Rapid.gauge y 1 ≤ ε)
    (h : f (x*y) = f x + f y + defect ε x y) :
    test ε f (single (x,y) 1) = 0 := by
  change q ε E (single (x,y) 1) + correction ε f (d₂₁ (trivialRep (Diff E))
    (single (x,y) (1:ℤ))) = 0
  rw [d₂₁_single,Rep.trivial_ρ_apply]
  change face ε x y + correction ε f (single y 1 - single (x*y) 1 + single x 1) = 0
  simp only [map_add,map_sub,correction,linearCombination_single,one_smul,h,honest ε hp a b]
  abel

end HaefligerThurston.CloseBar
