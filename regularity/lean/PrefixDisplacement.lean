import PrefixTorusHigh
/-!
# Sharp radius exponent for the two actual torus letters

With one clock condition of order H^(n+1), independent of r, the direct
and inverse displacements are bounded by C(n,N,r) t R H^(n+r).
-/
noncomputable section
namespace HaefligerThurston.Prefix.Torus
open MeasureTheory Smooth Phase
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {t H h R z : ℝ} {N : ℕ}
  {X : Jet ι}

def mass (ι : Type) [Fintype ι] (N : ℕ) := number ι ((N-1:ℕ):ℝ) * N
def rate (ι : Type) [Fintype ι] (N : ℕ) := slope ι ((N-1:ℕ):ℝ)
def clock (ι : Type) [Fintype ι] (N : ℕ) := (1+Fintype.card ι) * mass ι N * rate ι N
def derivativeCost (ι : Type) [Fintype ι] (N r : ℕ) := highCost ι r * mass ι N * rate ι N ^ r

lemma rate_one (ι : Type) [Fintype ι] [Nonempty ι] (hN : 2 ≤ N) : 1 ≤ rate ι N := by
  have h : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  exact one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three])
    (one_le_mul_of_one_le_of_one_le h (by exact_mod_cast (show 1 ≤ N-1 by omega)))

omit [Nonempty ι] in
lemma scaled (w : Effective t H h R N X) (ht : 0<t) (hu : t≤1) (hr : 0≤R)
    (hH : 1≤H) (hN : 2≤N) (x : Space ι) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (total t N X) x‖ ≤
      (mass ι N * t * R * H^Fintype.card ι) * (rate ι N * H)^r := by
  apply (w.high ht hu hr hH hN x r).trans
  unfold mass rate number slope nominal
  rw [←mul_assoc (3:ℝ) ((N-1:ℕ):ℝ),mul_pow]
  exact le_of_eq (by ring)

theorem displacement (w : Effective t H h R N X) (ht : 0<t) (hu : t≤1) (hr : 0≤R)
    (hH : 1≤H) (hN : 2≤N)
    (hs : clock ι N * t * R * H^(Fintype.card ι+1) ≤ 1/2)
    (hz : |z| ≤ 1) (r : ℕ) :
    Evaluation.Frechet r (derivativeCost ι N r * t * R * H^(Fintype.card ι+r))
      (fun x => wind (total t N X) z x - x) := by
  have hv : 0 ≤ mass ι N := by unfold mass number;positivity
  have hl := one_le_mul_of_one_le_of_one_le (rate_one ι hN) hH
  have he : (1+Fintype.card ι) * ((mass ι N * t * R * H^Fintype.card ι) * (rate ι N * H)) ≤ 1/2 := by
    unfold clock at hs
    rw [pow_succ] at hs
    linarith
  have e := (total_regular t w.regular).high hz hl (by positivity) he
    (scaled w ht hu hr hH hN) r
  have eq : highCost ι r * (mass ι N * t * R * H^Fintype.card ι) * (rate ι N * H)^r =
      derivativeCost ι N r * t * R * H^(Fintype.card ι+r) := by
    rw [mul_pow,pow_add,derivativeCost];ring
  rwa [eq] at e

theorem both_displacements (w : Effective t H h R N X) (ht : 0<t) (hu : t≤1) (hr : 0≤R)
    (hH : 1≤H) (hN : 2≤N)
    (hs : clock ι N * t * R * H^(Fintype.card ι+1) ≤ 1/2) :
    ∃ g : Space ι ≃ₜ Space ι, ⇑g = omega (total t N X) ∧
      ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ g.symm ∧
      ∀ r, Evaluation.Frechet r (derivativeCost ι N r * t * R * H^(Fintype.card ι+r))
        (fun x => g x - x) ∧
        Evaluation.Frechet r (derivativeCost ι N r * t * R * H^(Fintype.card ι+r))
          (fun x => g.symm x - x) := by
  have e := total_regular t w.regular
  exact ⟨e.homeo 1,rfl,e.atTime 1,e.atTime (-1),fun r =>
    ⟨displacement w ht hu hr hH hN hs (z:=1) (by norm_num) r,
      displacement w ht hu hr hH hN hs (z:= -1) (by norm_num) r⟩⟩

end HaefligerThurston.Prefix.Torus
