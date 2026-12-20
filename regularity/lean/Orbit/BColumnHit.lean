import Orbit.BColumnDefs

/-! Evaluation of the selected column on flat sequences and on the color witnesses. -/

noncomputable section
namespace HTOrbit.B
variable {d : Shape} {G : Type} [Group G] [Countable G]
    {F : I d → G} {flatG : G → Prop}

theorem orbit_tie (s : V.Space G) (x : s.X) (u a : s.O x) :
    s.tie (s.T u.val x) (a.val * u.val⁻¹) 1 ↔ a = u := by
  rw [s.tie_shift, inv_mul_cancel_right, one_mul, ← s.rep_eq, s.rep_val, s.rep_val]

theorem column_tie (P : Profile d G F flatG) (x : P.X) (u a : P.space.O x) :
    P.tie (P.lift u.val x).1 (a.val * u.val⁻¹) 1 ↔ a = u :=
  orbit_tie P.space x u a

theorem column_hit (P : Profile d G F flatG) (x : P.X) (v : P.space.O x → ℝ)
    (i j : I d) (u : P.space.O x) :
    column P x v (F i) j u = if i = j then (weight P x u * v u) • axis j else 0 := by
  funext k
  unfold column
  rw [tsum_eq_single u]
  · by_cases hij : i = j
    · have hh := P.hit i j _ _ hij ((column_tie P x u u).mpr rfl)
      simp only [ite_eq_left hij, Profile.K, hh, weight, Profile.coeff,
        Pi.smul_apply, smul_eq_mul]
      rw [hij]
      ring
    · have hm := P.miss i j (P.lift u.val x).1 (u.val * u.val⁻¹) (fun h => hij h.1)
      simp only [ite_eq_right hij, Profile.K, hm, Pi.zero_apply, mul_zero, zero_mul]
  · intro a ha
    have hm := P.miss i j (P.lift u.val x).1 (a.val * u.val⁻¹)
      (fun h => ha ((column_tie P x u a).mp h.2))
    simp only [Profile.K, hm, Pi.zero_apply, mul_zero, zero_mul]

theorem column_zero (P : Profile d G F flatG) (x : P.X) (v : P.space.O x → ℝ)
    (g : G) (hg : flatG g) (i : I d) (u : P.space.O x) :
    column P x v g i u = 0 := by
  funext k
  simp [column, Profile.K, P.V_flat g hg]

end HTOrbit.B
