import FourierLightFamily
/-!
# All-order chart constants independent of the selected tower and initial width
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real Smooth AffinePlot.Sheets Prefix Prefix.Graded Prefix.Torus
open scoped Classical Topology ContDiff
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {t : Bootstrap.Parameters} {Q : Round.Plan ι t}
    {i r n k K : ℕ} {g : Lifts ι} {ε d : ℝ}

namespace Light
variable {j : J} {q z : Row Unit} {u : Light Q J}

open Gauge Rapid
variable {S : Set (Space ι)} {p a : Actual ι}


def peak (u : Light Q J) (r : ℕ) := (u.bounded r).choose
def diameter (u : Light Q J) (r : ℕ) := (u.variation r).choose
def variationBound (u : Light Q J) (r : ℕ) :=
  (r.factorial:ℝ)*(u.peak r+1)^r * u.diameter r

lemma peak_one (u : Light Q J) (r : ℕ) : 1≤u.peak r := (u.bounded r).choose_spec.1
lemma diameter_one (u : Light Q J) (r : ℕ) : 1≤u.diameter r := (u.variation r).choose_spec.1

def start (u : Light Q J) (K : ℕ) : Rates where
  small := threshold K
  high := u.peak
  pair := u.variationBound
  joint _ _ := 0
  nn := (threshold_pos _).le
  ha r := zero_le_one.trans (u.peak_one r)
  pa r := by
    have m := u.diameter_one r
    have a := u.peak_one r
    unfold variationBound;positivity
  ja _ _ := le_rfl

def setup (u : Light Q J) (K : ℕ) (S : Set (Space ι)) (j : J) (q : Row Unit) : Setup ι where
  cutoff := K
  sym := S
  initial := u.start K
  small := le_rfl
  scale := shrink (u.τ j) q
  nonneg := (shrink_pos _ _).le
  unit := shrink_small _ _

lemma acts (b : Charted (u.τ j) K) (e : (u.τ j).Born z (Mix.pick p))
    (a : (torus ι).ρ (Mix.pick p)=p) (h : p∈Scope.group S) :
    Gauge.Actor S (u.start K) (Mix.pick p) := by
  obtain ⟨v,hv,hv'⟩ := h
  have hb : Budget (2^Q.D*Q.p) (threshold K) ((u.τ j).family.clock.first z.1) := by
    change Budget _ _ (((u.τ j).path _).tower.T 0)
    rw [((u.τ j).path z.1).first];exact b _
  exact ⟨(u.τ j).motion.low_actor (threshold_pos _) hb e,
    fun r => (u.bounded r).choose_spec.2 j z _ e,
    (torus ι).same_sym (a.trans hv.symm) hv'⟩

lemma pair_ok (b : Charted (u.τ j) K) (e : (u.τ j).Good z p a)
    (h : shrink (u.τ j) z ≤ shrink (u.τ j) q)
    (f : p∈Scope.group S) (g : a∈Scope.group S) :
    Pair S (u.start K) (shrink (u.τ j) q) p a := by
  refine ⟨acts b e.left e.projects.1 f,acts b e.right e.projects.2 g,e.projects,?_⟩
  intro r
  have hl := (u.variation r).choose_spec.2 j z _ e.close
  have hh := (u.bounded r).choose_spec.2 j z _ e.right
  have hd := zero_le_one.trans (u.diameter_one r)
  have hp := u.peak_one r
  have hv := hl.trans (mul_le_mul_of_nonneg_left h hd)
  rw [Tower.relative]
  exact resize (Tower.composition ((Tame.size _ r).mono le_rfl hv)
    ((Tame.size _ r).mono le_rfl hh)) le_rfl
      (le_of_eq (by change _ = _ * u.variationBound r;unfold variationBound peak diameter;ring))

lemma allow (b : Charted (u.τ j) K) (h : shrink (u.τ j) z ≤ shrink (u.τ j) q)
    (S : Set (Space ι)) :
    Diagram.Accept (u.τ j) z S (u.setup K S j q).cluster := by
  intro W w e
  exact ⟨W,fun _ _ ha _ hb => pair_ok b (w _ ha _ hb) h (e _ ha) (e _ hb),Set.Subset.rfl⟩

theorem adjacent (b : Charted (u.τ j) K) (q : Row Unit) (S : Set (Space ι)) :
    Diagram.Accept (u.τ j) q S (u.setup K S j q).cluster ∧
    Diagram.Accept (u.τ j) (Tower.succ q) S (u.setup K S j q).cluster :=
  ⟨allow b le_rfl S,allow b (shrink_next ..) S⟩

end Light

end HaefligerThurston.Fourier.Tower
