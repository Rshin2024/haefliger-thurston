import FourierGaugeCosts
/-!
# The controlled vertex sets form an actual multiplicative cluster
-/
noncomputable section
namespace HaefligerThurston.Fourier.Gauge
open Rapid AffinePlot AffinePlot.Sheets Smooth Prefix Prefix.Torus
open scoped Topology ContDiff NNReal Classical

variable {ι X Y : Type} [Fintype ι] {n m k j r K : ℕ}
  {a b c d ε : ℝ} {A B : ℕ → ℝ} {g h f v : Lifts ι}
  {S : Set (Space ι)} {R T : Rates} {γ : Setup ι} {p q u v' : Actual ι}

open Tower

structure Actor (S : Set (Space ι)) (R : Rates) (g : Lifts ι) : Prop where
  small : torusGauge g 1 ≤ R.small
  high : ∀ r, torusGauge g r ≤ R.high r
  symmetry : commutes S (action g)

lemma Actor.up (x : Actor S R g) (e : R.Le T) : Actor S T g :=
  ⟨x.small.trans e.low,fun r => (x.high r).trans (e.high _),x.symmetry⟩

lemma Actor.one (S : Set (Space ι)) (R : Rates) : Actor S R 1 :=
  ⟨by rw [Tower.gauge_one];exact R.nn,fun _ => by rw [Tower.gauge_one];exact R.ha _,fun _ _ _ => rfl⟩

lemma Actor.short (x : Actor S R g) (e : R.small ≤ 1/8) : SmallLift g :=
  fun z => ((Tame.size _ 1 z).value).trans (x.small.trans (e.trans (by norm_num)))

lemma Actor.mul (x : Actor S R g) (y : Actor S R h) (e : R.small ≤ 1/8) :
    Actor S R.grow (g*h) := by
  refine ⟨(Tower.gauge_mul x.small y.small).trans ?_,fun r =>
    (Tower.gauge_mul (x.high r) (y.high r)).trans (le_max_right _ _),commute_mul x.symmetry y.symmetry⟩
  change Tower.cost 1 R.small R.small ≤ 3*R.small
  rw [Tower.cost,Nat.factorial_one,Nat.cast_one,one_mul,pow_one]
  nlinarith [R.nn]

lemma Actor.mix {w : Fin (m+1)→Lifts ι} (x : ∀ i, Actor S R (w i))
    (t : Point m) (e : action g=linear w t) : Actor S R g := by
  constructor
  · apply torusGauge_le
    rw [AffinePlot.Sheets.displacement,e]
    exact linear_size t (fun i => (x i).small)
  · intro r;apply torusGauge_le
    rw [AffinePlot.Sheets.displacement,e]
    exact linear_size t (fun i => (x i).high r)
  · intro y hy;rw [e];exact linear_shift t (fun i => (x i).symmetry y hy)

lemma Actor.near (x : Actor S R g) (y : Actor S R h) (e : R.small ≤ 1/8) (z : Space ι) :
    ‖action g z-action h z‖ < 1/2 := by
  have a := ((Tame.size g 1 z).value.trans x.small).trans e
  have b := ((Tame.size h 1 z).value.trans y.small).trans e
  rw [AffinePlot.Sheets.displacement,Pi.sub_apply] at a b
  rw [←sub_sub_sub_cancel_right (action g z) (action h z) (id z)]
  exact (norm_sub_le _ _).trans_lt (by linarith)

structure Pair (S : Set (Space ι)) (R : Rates) (d : ℝ) (p q : Actual ι) : Prop where
  left : Actor S R (Mix.pick p)
  right : Actor S R (Mix.pick q)
  projects : (torus ι).ρ (Mix.pick p)=p ∧ (torus ι).ρ (Mix.pick q)=q
  diff : ∀ r, Size (action (Mix.pick p)-action (Mix.pick q)) r (d*R.pair r)

lemma Pair.up (x : Pair S R d p q) (e : R.Le T) (hd : 0≤d) : Pair S T d p q :=
  ⟨x.left.up e,x.right.up e,x.projects,fun r =>
    resize (x.diff r) le_rfl (mul_le_mul_of_nonneg_left (e.pair _) hd)⟩

lemma Pair.one (S : Set (Space ι)) (R : Rates) (hd : 0≤d) : Pair S R d 1 1 := by
  constructor
  · rw [Mix.pick_one];exact Actor.one ..
  · rw [Mix.pick_one];exact Actor.one ..
  · rw [Mix.pick_one,map_one];exact ⟨rfl,rfl⟩
  · intro r z i _
    rw [sub_self,show (0:Space ι→Space ι)=(fun _ => 0) from rfl,
      iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]
    exact mul_nonneg hd (R.pa _)

lemma pick_mul (x : Pair S R d p q) (y : Pair S R d u v')
    (e : R.grow.small≤1/8) : Mix.pick (p*u) = Mix.pick p*Mix.pick u :=
  (torus ι).selected_eq ((x.left.mul y.left (R.up.low.trans e)).short e)
    (by rw [map_mul,x.projects.1,y.projects.1])

lemma Pair.symm (x : Pair S R d p q) : Pair S R d q p :=
  ⟨x.right,x.left,x.projects.symm,fun r => Tower.Variation.reverse (x.diff r)⟩

end HaefligerThurston.Fourier.Gauge
