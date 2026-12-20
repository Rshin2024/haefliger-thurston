import PlaceSweep
import PlaceJourney
import ThinArrayLocal

/-!
# Simultaneous phase transport and exact restoration at address zero

One compact-time family implements every chosen set of steps having
the same increment. A lone initial position at address zero restores
the original map when the source expansion and the three compressions
balance.
-/

noncomputable section
namespace HaefligerThurston.Placement
open Rapid Set Metric Real Filter Assembly Assembly.Address

variable {S : Type} {I : S → Type} {a : ∀ s, Addresses (I s)}
  {A : All I → ℝ} {L D : S → ℝ} {R : Phases a} {K : ℝ}
  {F P : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

theorem simultaneous (h : Schedule a A L D) (ht : Tendsto L cofinite atTop)
    (hd : Rates.Dominates D L) (hK : 1 ≤ K) (c : ℝ) :
    ∃ p : S → ℝ → Diff (Space F P), Journey L D K c p ∧
      ∀ (R : Phases a) (x : (phase h R).source F P K), Repeats x →
        ∀ (U : Set (All I × ℕ)), U ⊆ Route.start (Phases.len R) →
          (∀ u ∈ U, Phases.delta R u = c) →
          ∀ o, p o 1 * (phase h R).gather hK (masked x U) o * (p o 1)⁻¹ =
            (phase h R).gather hK (masked x (Address.next '' U)) o := by
  obtain ⟨p,hp⟩ := journey F P K c h.lower h.middle ht hd
  exact ⟨p,hp,fun _ _ hx _ hu hc o => transport_next hK hx hu hc (hp.endRule o)⟩

lemma zero_chart {d L r : ℝ} (hd : 0 ≤ d) (hr : r ≤ 1/2) {z : Space F P}
    (hz : z ∈ window F P K r) :
    chart F P K L d 0 z = scaling F P (-(L+d)) z := by
  rw [chart_formula _ hd le_rfl hr hz,shift_zero,scaling_apply]

lemma zero_transform {d L r : ℝ} (hd : 0 ≤ d) (hr : r ≤ 1/2)
    {g : Diff (Space F P)} (hg : Fixes (window F P K r) g) :
    transform K L d 0 g = linearChange (scaling F P (-(L+d))) g := by
  apply Subtype.ext
  exact ThinArray.Region.agree_conj (x:=chart F P K L d 0) (y:=(scaling F P (-(L+d))).toEquiv)
    (z:=g.val) (fun _ hz => (zero_chart hd hr hz).symm) hg

lemma linear_add (s t : ℝ) (g : Diff (Space F P)) :
    linearChange (scaling F P s) (linearChange (scaling F P t) g) =
      linearChange (scaling F P (s+t)) g := by
  have he : (scaling F P t).trans (scaling F P s) = scaling F P (s+t) := by
    apply ContinuousLinearEquiv.ext
    funext z
    rw [ContinuousLinearEquiv.trans_apply,scaling_apply,scaling_apply,scaling_apply,
      exp_add,mul_smul,mul_assoc]
  rw [← he]
  rfl

theorem zero_restores {d L b ρ r : ℝ} (hd : 0 ≤ d) (hr : r ≤ 1/2)
    (e : ρ = b - L - d) {g : Diff (Space F P)}
    (hg : Fixes (window F P K r)
      (linearChange (scaling F P (-ρ)) (linearChange (scaling F P b) g))) :
    transform K L d 0 (linearChange (scaling F P (-ρ)) (linearChange (scaling F P b) g)) = g := by
  rw [zero_transform hd hr hg,linear_add (-ρ) b,show -ρ+b = L+d by linarith,← scaling_inverse]
  exact linear_cancel _ _

lemma Plan.lone {I : Type} {B : Plan I S} (hK : 1 ≤ K) (x : B.source F P K)
    (i : I) (h : ∀ j, B.owner j = B.owner i → j ≠ i → x.val j = 1) :
    B.gather hK x (B.owner i) = B.image K x.val i := by
  have e := (B.collection hK x).2
  apply FaithfulSMul.eq_of_smul_eq_smul (α:=Space F P)
  intro z
  change act (B.collected hK x (B.owner i)) z = act (B.image K x.val i) z
  by_cases hi : z ∈ B.tile F P K i
  · exact e.chart i _ hi
  rw [B.image_fixes hK x.property.2 i _ hi]
  by_cases he : ∃ j, B.owner j = B.owner i ∧ z ∈ B.tile F P K j
  · obtain ⟨j,hj,hz⟩ := he
    have hn : j ≠ i := by rintro rfl; exact hi hz
    rw [← hj,e.chart j _ hz,Plan.image,h _ hj hn,map_one]
    rfl
  · exact e.outside _ _ (fun j hj hz => he ⟨j,hj,hz⟩)

theorem initial_restoration {I : Type} {B : Plan I S} (hK : 1 ≤ K) (x : B.source F P K)
    (i : I) (hq : B.q i = 0) (h : ∀ j, B.owner j = B.owner i → j ≠ i → x.val j = 1)
    {b ρ : ℝ} (e : ρ = b - B.L (B.owner i) - B.D (B.owner i))
    {g : Diff (Space F P)}
    (hg : x.val i = linearChange (scaling F P (-ρ)) (linearChange (scaling F P b) g)) :
    B.gather hK x (B.owner i) = g := by
  rw [Plan.lone hK x i h,Plan.image,hq,hg]
  exact zero_restores (B.middle _) (B.small _) e (hg ▸ x.property.2 i)

end HaefligerThurston.Placement
