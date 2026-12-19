import FourierSpatial
/-!
# Initializing the actual clusters directly from displacement data

A preliminary approximation in the smaller frequency cube supplies both
the original effective witness and the extra raw comparison required
to recover spatial accuracy. The preliminary polynomial may be any
finite-band approximant, with no assumption on its derivatives.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Start
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open scoped Topology ContDiff

def seedCost (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) (H R : ℝ) :=
  R + (2*R)^(uniform_start ι n).choose + (1+loss ι H)*R

lemma seed_cost (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    Cost (Taylor.params ι n) (fun p => seedCost ι n p.H p.R) := by
  let s := Taylor.params ι n
  have a := Cost.allowance s
  have b := Cost.radius s
  have c := ((Cost.const s (by norm_num : (0:ℝ) ≤ 2)).mul a).pow (uniform_start ι n).choose
  exact (a.add c).add (((Cost.const s zero_le_one).add b.loss).mul a)

def power (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) := (seed_cost ι n).bound.choose

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n q : ℕ}
    {G : Type} [Monoid G] (s : Schedule ι H n) (π : Projection ι G) {f : Lifts ι}

lemma bound : seedCost ι n H.val s.R ≤ s.R^power ι n :=
  (seed_cost ι n).bound.choose_spec ⟨_,_,_,_,s.limits⟩

lemma prices : s.R ≤ s.R^power ι n ∧ (2*s.R)^(uniform_start ι n).choose ≤ s.R^power ι n ∧
    (1+loss ι H.val)*s.R ≤ s.R^power ι n := by
  have e := bound s
  have hr : 0 ≤ s.R := by linarith [s.limits.large]
  have hk := (basic ι (zero_le_one.trans H.property)).1
  have hv : 0≤(2*s.R)^(uniform_start ι n).choose := by positivity
  have hu : 0≤(1+loss ι H.val)*s.R := by positivity
  unfold seedCost at e
  exact ⟨by linarith,by linarith,by linarith⟩

def prepare : Schedule ι H n where
  t := s.t
  h := s.h
  R := s.R ^ power ι n
  sym := s.sym
  limits := ⟨s.pos,s.unit,s.limits.inner,s.limits.outer,
    s.limits.allowance.trans (prices s).1,s.limits.large.trans (prices s).1⟩

structure Initial (q : ℕ) (f : Lifts ι) : Prop where
  small : Near (s.t*s.R) (action f) id
  tail : ∃ P, Cube s.h P ∧ Near (s.t^((n+2)*(q+1))*s.R) (AffinePlot.Sheets.displacement f) P
  high : torusGauge f (q+1) ≤ s.R
  symmetry : commutes s.sym (action f)

variable {s}

theorem Initial.raw (u : Initial s q f) : Upgrade.Precise (prepare s) q f := by
  have he := prices s
  refine ⟨u.small.mono (mul_le_mul_of_nonneg_left he.1 s.pos.le),?_,u.high.trans he.1⟩
  obtain ⟨P,hP,h⟩ := u.tail
  have hh := select_residual H.property (regular f).smooth.continuous (hP.mono s.limits.outer) h
  apply hh.mono
  apply le_trans _ (mul_le_mul_of_nonneg_left he.2.2
    (pow_nonneg s.pos.le ((n+2)*(q+1))))
  exact le_of_eq (by ring)

lemma Initial.polynomial (u : Initial s q f) :
    ∃ F, Cube s.h F ∧ (∀ i k, ‖modes F i k‖ ≤ 2*s.R) ∧
      Near (s.t^(n+2)*(2*s.R)) (action f) (id+s.t • F) := by
  obtain ⟨P,hP,h⟩ := u.tail
  have hr : 0≤s.R := by linarith [s.limits.large]
  have e : n+2 ≤ (n+2)*(q+1) := Nat.le_mul_of_pos_right _ (by omega)
  have ht := pow_le_pow_of_le_one s.pos.le s.unit e
  have hb : Small (s.t*(2*s.R)) P := by
    intro x
    apply (norm_le_norm_sub_add (P x) (AffinePlot.Sheets.displacement f x)).trans
    have a := (h.symm x).trans (mul_le_mul_of_nonneg_right
      (ht.trans (pow_le_of_le_one s.pos.le s.unit (by omega))) hr)
    exact (add_le_add a (u.small x)).trans_eq (by ring)
  refine ⟨s.t⁻¹ • P,Taylor.scalar_cube hP _,fun i k => ?_,fun x => ?_⟩
  · rw [modes_scale,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr s.pos.le)]
    exact (mul_le_mul_of_nonneg_left (modes_bound hb i k) (inv_nonneg.mpr s.pos.le)).trans_eq
      (inv_mul_cancel_left₀ s.pos.ne' _)
  · rw [smul_inv_smul₀ s.pos.ne',Pi.add_apply,←sub_sub]
    exact (h x).trans (mul_le_mul ht (by linarith) hr (pow_nonneg s.pos.le _))

theorem Initial.witness (u : Initial s q f) :
    ∃ J, (prepare s).HasWitness 0 f J := by
  obtain ⟨F,hF,hC,h⟩ := u.polynomial
  have a : Graded.Range s.t H.val s.h (2*s.R) :=
    ⟨s.pos,s.unit,s.limits.inner,s.limits.outer,by linarith [s.limits.allowance,s.limits.large],
      by linarith [s.limits.large]⟩
  have e := ((uniform_start ι n).choose_spec _ _ _ _ a _ _ hF hC h).1
  refine ⟨logAt n F,?_⟩
  rw [Schedule.HasWitness,Schedule.rad_zero,Schedule.bound_zero]
  exact Graded.enlarge s.pos.le (prices s).2.1 e

theorem enter (e : (prepare s).Live 0) (S : Set (Lifts ι)) (h : ∀ f ∈ S, Initial s q f)
    (p : ∀ f ∈ S, ∀ g ∈ S, Near (s.t^(n+2)*s.R) (action f) (action g)) :
    ((prepare s).actual π).good 1 (π.ρ '' S) ∧ Upgrade.Raw (prepare s) π (π.ρ '' S) q := by
  constructor
  · apply (prepare s).initial_set π e S (fun f hf => (h f hf).witness)
      (fun f hf => (h f hf).symmetry)
    intro f hf g hg
    rw [Schedule.bound_zero]
    exact (p f hf g hg).mono (mul_le_mul_of_nonneg_left (prices s).1 (pow_nonneg s.pos.le _))
  · rintro _ ⟨f,hf,rfl⟩
    exact ⟨f,rfl,(h f hf).raw⟩

end HaefligerThurston.Fourier.Start
