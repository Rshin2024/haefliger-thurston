import Pair.ZInterface
import Pair.ZApprox
import Pair.ZUnique

/-! Longitudinality on the product of spatial marks and frequency.
Reweighting by the transformed frequency is exact at each empirical stage. -/
noncomputable section
namespace HTPair
open MeasureTheory Filter
open scoped Topology

variable {d : Shape} {G : Type} [Group G] {a : G →* Maps d} {R : ℝ}
    {N : ℕ → ℕ} {gr : ∀ m, Grid d (N m)}

private def freqEntry (P : Marked d G a N gr R) (b : G) (j : I d) :
    C(P.Y × Freq d,ℝ) where
  toFun y := trans (P.A b y.1) y.2.val j
  continuous_toFun := continuous_snd.subtype_val.inner
    (((P.A_cont b).comp continuous_fst).clm_apply (continuous_const (y := basis j)))

private lemma freqEntry_mark (P : Marked d G a N gr R) (b : G) (j : I d)
    (w : C(P.Y × Freq d,ℝ)) (m : ℕ) :
    (fun k t q => (freqEntry P b j * w) (P.marks m k t,q)) =
      zScale (a b m) j (fun k t q => w (P.marks m k t,q)) := by
  funext k t q
  change trans (P.A b (P.marks m k t)) q.val j * w (P.marks m k t,q) =
    trans (fderiv ℝ (a b m : E d → E d) t) q.val j * w (P.marks m k t,q)
  rw [P.A_marks]

/-- Each projected tensor satisfies every slotwise longitudinality equation
at almost every marked point and frequency simultaneously. -/
theorem Z_long {d : Shape} : ZLaw d := by
  intro x r β amp L W G _ a R P hL ha g i b V hv hp
  refine z_unique V hv (freqEntry P b) ?_
  intro l p j w
  let U := fun m k t q => w (P.marks m k t,q)
  have hobs (t : Ind d) (k : I d) :
      Tendsto (fun m => zObs (W.G m) (W.z m) i (a g m) (a b m) (U m) t k)
        (hyperfilter ℕ).toFilter
        (𝓝 (∫ y, V y t * (freqEntry P b k * w) y ∂P.μ.prod (law d))) := by
    refine (hp t (freqEntry P b k * w)).congr ?_
    intro m
    rw [freqEntry_mark P b k w m]
    rfl
  have hdiff := (hobs l j).sub (hobs (Function.update l p j) (l p))
  have hz := z_approx hL W.hN W.data W.valid (ha g) (ha b) (P.approx w) i l p j
  exact sub_eq_zero.mp (tendsto_nhds_unique hdiff (hz.mono_left Nat.hyperfilter_le_atTop))

#print axioms Z_long

end HTPair
