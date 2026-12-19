import HigherRealTransfer
import JetConclusion
import WeightedCEBandQuotient

/-! The corrected comparison on the actual supported jet quotients. -/
noncomputable section
namespace HaefligerThurston.Jets.Supports
open WeightedCE WeightedCE.Grading Sharp

variable {A R : Type} [CommRing A] [Algebra ℚ A] [DecidableEq R] [Fintype R]
    (D : Supports R A) (J : Type) {s t : ℝ}

abbrev SLevels := Set.Ici (0:ℝ)

def tower (s : SLevels) : Ideal (MvPolynomial (Variables R J) A) :=
  lifted (D.I s.val) (Variables R J)

omit [Fintype R] in
lemma tower_stable (s : SLevels) : Jets.Stable (D.jet J) (D.tower J s) :=
  lift_stable (D.stable s.val) J

def tower_link (s t : SLevels) (h : s<t) : Plateau (D.tower J s) (D.tower J t) :=
  (D.link s.property h).lift _

omit [Fintype R] in
def Bounds (K a b N U k : ℕ) : Prop :=
  1 ≤ b ∧ (K+1)*b ≤ a ∧ 1 ≤ k ∧ 1 ≤ U ∧ (k*(U-1)<N ∨ U+K*b ≤ N)

lemma one_arity (hs : 0 ≤ s) (hst : s<t) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ b a N U k : ℕ,
      Bounds K a b N U k → k ≤ Fintype.card R →
      ∀ (hba : b ≤ a) (hUN : U ≤ N),
        Kills (projected (D.inclusion J hs hst) hba hUN) k := by
  let s' : SLevels := ⟨s,hs⟩
  let t' : SLevels := ⟨t,hs.trans hst.le⟩
  obtain ⟨K,hK,H⟩ := WeightedJets.comparison (D.tower J) (D.tower_stable J)
    (D.tower_link J) (show s'<t' from hst) (D.region J s) (D.region J t)
    (D.jcollar J hs hst).sub
  refine ⟨K.toNat,by omega,?_⟩
  intro b a N U k hb hk hba hUN
  obtain ⟨hb,ha,hk',hu,hcut⟩ := hb
  have e : ((K.toNat : ℕ) : ℤ) = K := Int.toNat_of_nonneg (by omega)
  have ha' : (K+1)*(b:ℤ) ≤ a := by
    rw [←e]
    exact_mod_cast ha
  have hcut' : (k:ℤ)*((U:ℤ)-1)<N ∨ (U:ℤ)+K*b ≤ N := by
    rw [←e,show (U:ℤ)-1=((U-1:ℕ):ℤ) by omega]
    exact_mod_cast hcut
  exact ((D.inclusion J hs hst).projection_iff (ha:=Int.natCast_nonneg a)
    (hb:=Int.natCast_nonneg b) (Int.ofNat_le.mpr hba) (Int.ofNat_le.mpr hUN) k).mpr
      (H _ (by exact_mod_cast hb) _ _ _ ha' k hk' hk hcut')

end HaefligerThurston.Jets.Supports
