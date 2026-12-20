import Orbit.FPatch
import Orbit.FLocal
import Orbit.FBound
import Orbit.FError

/-! Uniform derivative and approximation estimates for every cell color. -/

noncomputable section
namespace HTOrbit.F
open Filter FiniteOrderTools.Rapid
open scoped Topology ContDiff

variable {d : Shape} {n : ℕ} {G : Grid d n} {x : E d} {r β B τ ε : ℝ}

def jetCap (d : Shape) (B a : ℝ) := (2 : ℝ)^(d.d+1)*B*a

theorem Cells.patch (h : Cells G x r β B) (hB : 1 ≤ B) (ha : 0 ≤ G.amp)
    (ht : 0 < τ) (he : 0 < ε)
    (hst : jetCap d B G.amp ≤ τ * wh n ^ 10) (hse : jetCap d B G.amp ≤ ε * wh n ^ 2)
    (z : Cell d n → Tone d) (hz : ∀ j, Valid n (z j)) (i : Fin d.p) (y : E d) :
    Patch (vector G z i) (G.tensor z i 1) (jetCap d B G.amp) τ ε y := by
  have hK : 0 ≤ jetCap d B G.amp := by
    have hb0 := zero_le_one.trans hB
    unfold jetCap
    positivity
  rcases h.local_expr z hz i y with ⟨j, _, hw, hv⟩ | ⟨hw,hv⟩
  · have hw1 : 1 ≤ wh n := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    have hw8 : 1 ≤ wh n ^ 8 := one_le_pow₀ hw1
    have htone := hz j
    have hρ := (pow_le_pow_right₀ hw1 (by norm_num : 8 ≤ 10)).trans htone.low
    have hρ0 := zero_lt_one.trans_le (hw8.trans hρ)
    have hs := atom_size (p := (z j).phase) ha (h.reg j) htone.unit hB hw8 hρ (h.jets j)
    refine ⟨_, _, htone.unit, atom_smooth (h.reg j) _ _ _ _, hw, hs.1, ?_, ?_⟩
    · have hlow : jetCap d B G.amp / (z j).ρ ≤ τ :=
        (div_le_iff₀ hρ0).mpr (hst.trans (mul_le_mul_of_nonneg_left htone.low ht.le))
      exact fun a => (hs.2 a).mono le_rfl hlow
    · intro l
      rw [hv l]
      have htop : jetCap d B G.amp * (wh n ^ 8 / (z j).ρ) ≤ ε := by
        rw [← mul_div_assoc, div_le_iff₀ hρ0]
        calc
          _ ≤ (ε * wh n ^ 2) * wh n ^ 8 :=
            mul_le_mul_of_nonneg_right hse (zero_le_one.trans hw8)
          _ = ε * wh n ^ 10 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left htone.low he.le
      exact (atom_error (p := (z j).phase) ha (h.reg j) htone.unit hB hw8 hρ
        (fun m hm => h.jets j m hm y) l).trans htop
  · exact Patch.zero hw hv hK ht.le he.le

end HTOrbit.F

