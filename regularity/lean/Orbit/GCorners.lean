import Orbit.GBase
import FiniteCritical.PackInverse

/-! # Small vertices of the staircase cube of disjoint displacements -/
noncomputable section
namespace HTOrbit.G
open FiniteOrderTools

/-- A partial sum of the displacements gives an actual diffeomorphism
with the same support bound and with all jets controlled up to order d+1. -/
private theorem partial_perm {d : Shape} {δ a : ℝ} (hδ : 0 < δ)
    (hb : (d.p : ℝ) * δ ≤ a) (ha : a < 1) (f : Colors d)
    (hf : ∀ i, Critical.Small (d.d+1) 1 δ (f i)) (s : Finset (Fin d.p)) :
    ∃ w : D d, (∀ x, w x = x + ∑ i ∈ s, (f i x - x)) ∧ Critical.Small (d.d+1) 1 a w := by
  let u (i : Fin d.p) := Critical.Pack.disp (f i)
  have hu (i) : ContDiff ℝ (d.d+1 : ℕ) (u i) := (hf i).regular.sub contDiff_id
  have hd : ContDiff ℝ (d.d+1 : ℕ) (∑ i ∈ s, u i) := by
    change ContDiff ℝ (d.d+1 : ℕ) (fun x => (∑ i ∈ s, u i) x)
    simp_rw [Finset.sum_apply]
    exact ContDiff.sum fun i _ => hu i
  have hs : Rapid.Size (∑ i ∈ s, u i) (d.d+1) a := by
    intro x k hk
    rw [iteratedFDeriv_sum_apply (f := u)
      (fun i _ => (Critical.Calculus.lower (hu i) hk).contDiffAt)]
    refine (norm_sum_le _ _).trans ?_
    have hcard : (s.card : ℝ) ≤ (d.p : ℝ) := by
      exact_mod_cast (show s.card ≤ d.p by simpa using Finset.card_le_univ s)
    calc
      _ ≤ ∑ _i ∈ s, δ := Finset.sum_le_sum fun i _ => (hf i).size x k hk
      _ = s.card * δ := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ (d.p : ℝ) * δ := mul_le_mul_of_nonneg_right hcard hδ.le
      _ ≤ a := hb
  obtain ⟨w,hw,hwf,hwi⟩ := Critical.Pack.small_perm (Nat.succ_pos d.d) hd hs ha
  have he (x : E d) : w x = x + ∑ i ∈ s, (f i x - x) := by
    rw [Critical.Pack.perm_eq_add_disp w x,hw,Finset.sum_apply]
    rfl
  refine ⟨w,he,?_,hwf,hwi,?_⟩
  · intro x hx
    rw [he,Finset.sum_eq_zero (fun i _ => sub_eq_zero.mpr ((hf i).supp x hx)),add_zero]
  · change Rapid.Size (Critical.Pack.disp w) (d.d+1) a
    rwa [hw]

/-- In slot j keep exactly the colors at positions j and later in the order.
At a moved point all but one summand vanish, even at the two end vertices. -/
theorem small_corners (d : Shape) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : Colors d, Apart f →
      (∀ i, Critical.Small (d.d+1) 1 δ (f i)) →
      ∃ V : Corners f, ∀ σ j, Critical.Small (d.d+1) 1 η (V.v σ j) := by
  let a := min η (1/2 : ℝ)
  have ha : 0 < a := lt_min hη (by norm_num)
  have hp : 0 < (d.p : ℝ) := by
    exact_mod_cast (show 0 < d.p by have := d.hp; omega)
  let δ := a / (d.p : ℝ)
  have hδ : 0 < δ := div_pos ha hp
  have hb : (d.p : ℝ) * δ ≤ a := (mul_div_cancel₀ a hp.ne').le
  have hlt : a < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨δ,hδ,?_⟩
  intro f apart hf
  let s (σ : Order d) (j : Fin (d.p+1)) :=
    Finset.univ.filter (fun i : Fin d.p => j.val ≤ (σ.symm i).val)
  choose v hv hsmall using fun σ j => partial_perm hδ hb hlt f hf (s σ j)
  refine ⟨⟨v,?_,?_⟩,fun σ j => (hsmall σ j).mono le_rfl (min_le_left _ _)⟩
  · intro x hx σ j
    rw [hv]
    simp [hx]
  · intro x i hi σ j
    have other (k : Fin d.p) (hk : k ≠ i) : f k x = x :=
      (apart i k hk.symm x).resolve_left hi
    rw [hv]
    split
    next h =>
      have him : i ∈ s σ j := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      rw [Finset.sum_eq_single_of_mem i him (fun k _ hk => sub_eq_zero.mpr (other k hk))]
      abel
    next h =>
      have hni : i ∉ s σ j := fun hi' => h (Finset.mem_filter.mp hi').2
      rw [Finset.sum_eq_zero (fun k hk =>
        sub_eq_zero.mpr (other k (fun e => hni (e ▸ hk)))),add_zero]

end HTOrbit.G
