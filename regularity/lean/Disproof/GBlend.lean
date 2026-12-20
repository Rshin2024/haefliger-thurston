import Disproof.GBase
import FiniteCritical.ComponentStraight
import FiniteDirect.TransportFamily

/-! # Small affine simplices of compactly supported C² diffeomorphisms -/
noncomputable section
namespace HTNegative.G
open FiniteOrderTools
open scoped ContDiff

/-- Convexity of the displacement bounds gives permutations on the simplex.
The affine formula on ambient parameters gives joint forward regularity. -/
theorem affine_exists : ∃ δ : ℝ, 0 < δ ∧ ∀ w : Fin 3 → D,
    (∀ i, Critical.Small 2 1 δ (w i)) → ∃ t : J 2, Affine w t := by
  refine ⟨1/2, by norm_num, ?_⟩
  intro w hw
  let d (i : Fin 3) := Critical.Pack.disp (w i)
  have hd (i) : ContDiff ℝ (2 : ℕ) (d i) := (hw i).regular.sub contDiff_id
  let u (s : FiniteTransport.Δ 2) := ∑ i : Fin 3, s.val i • d i
  have hu (s) : ContDiff ℝ (2 : ℕ) (u s) := by
    change ContDiff ℝ (2 : ℕ) (fun x => u s x)
    simp_rw [u, Finset.sum_apply, Pi.smul_apply]
    exact ContDiff.sum fun i _ => (hd i).const_smul (s.val i)
  have hb (s) : Rapid.Size (u s) 2 (1/2) := by
    intro x j hj
    let v (i : Fin 3) := s.val i • d i
    have hv (i) : ContDiff ℝ j (v i) :=
      (Critical.Calculus.lower (hd i) hj).const_smul (s.val i)
    change ‖iteratedFDeriv ℝ j (∑ i, v i) x‖ ≤ _
    rw [iteratedFDeriv_sum_apply (f := v) (fun i _ => (hv i).contDiffAt)]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i, s.val i * (1/2 : ℝ) :=
        Finset.sum_le_sum fun i _ =>
          Critical.Component.scaled_size (hd i) (hw i).size _ (s.property.1 i) x j hj
      _ = 1/2 := by rw [← Finset.sum_mul, s.property.2, one_mul]
  choose p he _hf hback using fun s =>
    Critical.Pack.small_perm (by decide : 1 ≤ 2) (hu s) (hb s) (by norm_num)
  have hp (s : FiniteTransport.Δ 2) (x : E) :
      p s x = ∑ i, s.val i • (w i x) := by
    rw [Critical.Pack.perm_eq_add_disp, he]
    simp only [u, Finset.sum_apply, Pi.smul_apply, d, Critical.Pack.disp,
      Pi.sub_apply, id_eq, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      s.property.2, one_smul]
    abel
  have hjoint : FiniteTransport.Joint (n := 2) (k := 2) p := by
    apply FiniteTransport.Joint.of_global
      (fun z => ∑ i, z.1 i • (w i z.2))
    · apply ContDiff.sum
      intro i _
      exact ((contDiff_apply ℝ ℝ i).comp contDiff_fst).smul
        ((hw i).regular.comp contDiff_snd)
    · exact fun s x => (hp s x).symm
  have hs : ∀ s, Critical.Shift.Supported (Metric.closedBall (0:E) 1) (p s) := by
    intro s x hx
    rw [hp]
    simp_rw [fun i => (hw i).supp x hx]
    rw [← Finset.sum_smul, s.property.2, one_smul]
  exact ⟨⟨_, hjoint.valid_of_back ⟨1,hs⟩ hback⟩, p, rfl, hp⟩

end HTNegative.G
