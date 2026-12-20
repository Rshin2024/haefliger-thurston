import FourierSeedUniform
/-!
# Starting all sufficiently late members with a single sequence of adaptive orders
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Seed
open Finsupp hiding some
open Wall Wall.Tuples.Tensor Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Paired
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open scoped Classical
variable {ι : Type} [Fintype ι] {k n d p m r L : ℕ}
    {U : Set (Lifts ι)} {x : Normal (Actual ι)} {y : Col Unit (Actual ι)}
    {T δ : ℝ}

open Filter Real Bootstrap.Diagonal
open scoped Topology
variable [DecidableEq ι] [Nonempty ι] {Z : Prefix.Phase.Frame ι} {v : Pass.Solution Z}
    {b : ℕ→ℕ} {z : ℕ→Normal (Actual ι)} {f : ℕ→Set (Lifts ι)} {cap : ℕ}

lemma times {k : ℕ→ℕ} (hb : Tendsto b atTop atTop) :
    Tendsto (fun j => Bootstrap.Diagonal.time b j (k j)) atTop atTop := by
  apply tendsto_atTop_mono _ ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hb)
  intro j
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by
    unfold ratio;exact_mod_cast (Nat.succ_pos (k j)))

def tail {X : Type} (f : ℕ→X) (r : ℕ) := fun j => f (j+r)

theorem simultaneous (v : Pass.Solution Z) (hd : 0<v.plan.d)
    (hb : Tendsto b atTop atTop) (u : Small b f)
    (a : ∀ j, Terms (simplex (f j) v.plan.d) m (z j))
    (c : ∀ j, (Refinement.Tuples.translations _).q (Tuples.d _ (z j)) = 0) :
    ∃ r : ℕ, Nonempty (Series v (tail b r) (tail z r) m) := by
  choose y hy e using fun j => normalize (a j)
  let M := fun j => high (y j)
  let err := fun j => value (f j) 1
  obtain ⟨k,hk,h⟩ := choose_start (M:=M) (err:=err) v.parameters (Pass.cost v.plan)
    v.plan.α hb u.rapid (norm_fixed hb u hy)
  let s := fun j => Bootstrap.Diagonal.time b j (k j)
  have hs : Tendsto s atTop atTop := times hb
  have ready : ∀ᶠ j in atTop, ∃ r : Launch v (s j) ⌊s j⌋₊ m (z j),
      r.seed.start.M=M j ∧ r.seed.start.w=load v m ∧
      Gauge.Charted r.trace (Diagram.diagramRate v.plan.p) := by
    filter_upwards [h,hs.eventually (at_start v hd m),u.fixed 1,u.fixed v.parameters.r₀]
      with j ht start lo hi
    have a : f j ⊆ source ι v.plan.α (s j) v.parameters.r₀ :=
      fun _ hg => ⟨(le_value lo hg).trans ht.small,hi _ hg⟩
    exact start _ ((order_base _ _).trans ht.cap) _ _ (e j)
      ((hy j).relax (fun _ => Centered.weaken a)) (c j)
  obtain ⟨r,hr⟩ := eventually_atTop.mp ((h.and ready).and (hb.eventually (eventually_gt_atTop 0)))
  have w (j : ℕ) := hr (j+r) (Nat.le_add_left _ _)
  choose run he hw hd' using fun j => (w j).1.2
  exact ⟨r,⟨tail k r,tail M r,tail err r,hk.comp (tendsto_add_atTop_nat r),
    fun j => (w j).2,hb.comp (tendsto_add_atTop_nat r),fun j => let e := (w j).1.1;
      ⟨e.small,e.through,e.cap,e.slowOrder,e.slowTime,e.slowLog⟩,
    run,he,hw,hd'⟩⟩

end HaefligerThurston.Fourier.Tower.Seed
