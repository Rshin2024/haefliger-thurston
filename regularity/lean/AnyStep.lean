import AnyHigh
import AnyPrefixBounds

/-! Assembly of the complete one-stage program. The finite formal lists
and thresholds are fixed before the inputs to the stages are supplied. -/
noncomputable section
namespace HaefligerThurston.Dimension

variable {dim : ℕ}

open HaefligerThurston.Summation HaefligerThurston.Hopf.Rewrite
open HaefligerThurston.Rapid HaefligerThurston.Tame HaefligerThurston.RowRate
open HaefligerThurston.Post MeasureTheory Metric
open HaefligerThurston
open scoped ContDiff


open Evaluation.Slots

variable (μ : Measure (HaefligerThurston.DimSpace dim)) [μ.IsAddHaarMeasure] {J : ℕ}

omit [μ.IsAddHaarMeasure] in
lemma admitted_base {P : Collar.Sobolev.Result μ J} {b : Budget} {i : ℕ}
    {x : ℝ} {M : ℕ → ℝ} {g : (HaefligerThurston.DimGroup dim)}
    (hb : depth P+1 ≤ b.L) (hp : 0 < x) (hu : x ≤ 1) (hm : ∀ n, 0 ≤ M n)
    (h : Admitted μ (depth P) b.L i x M g) : Base P b i x M g := by
  refine ⟨h.1.enlarge (by unfold Post.outer;linarith [(stageWidth i).property.1]),
    (Rapid.gauge_mono _ hb).trans (h.2.1.trans (pow_le_pow_of_le_one hp.le hu (by decide))),?_⟩
  intro n hn
  apply (h.2.2 _ hn).trans
  have k := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (n:=i+1) (b.Cone n)) (one_le_pow₀ (n:=b.P) ((one_le_inv₀ hp).mpr hu))
  exact (le_add_of_nonneg_left zero_le_one).trans
    (le_mul_of_one_le_left (add_nonneg zero_le_one (hm n)) k)

variable {s₀ s t : ℝ} {hs : 0 < s₀} {h : s₀ < s} {k : s < t} {hN : 4 < 800}

set_option maxHeartbeats 1000000 in
theorem from_template (T : Template (Fin (dim+2)) hs h k hN) (he : t ≤ 1)
    (P : Collar.Sobolev.Result μ J) (m : ℕ) :
    Nonempty (Program μ m) := by
  let K := T.plan.tests.K
  let B := T.plan.tests.book J
  have dk := depth_core P
  have dn : Module.finrank ℝ (HaefligerThurston.DimSpace dim) + 2 ≤ 2*depth P := by
    rw [finrank_euclideanSpace,Fintype.card_fin]
    unfold coreDim Factor.Concrete.core Factor.Geometry.Data.bottom at dk
    rw [Fintype.card_fin] at dk
    omega
  obtain ⟨b,hL,run⟩ := Post.Dimension.allowed μ T he (depth P) (depth P) dn
  have coreL := dk.trans ((Nat.le_succ _).trans hL)
  obtain ⟨d,hd,F,hF,prep⟩ := DimPrefix.bounds μ B m (depth P) b.L dk coreL
  obtain ⟨C,hC,l⟩ := local_bounds P K b
  obtain ⟨r⟩ := rates (μ:=μ) K b F hF
  have clock : AtScale (fun i x => x * d^(i+1) ≤ 1 ∧ x * b.D^(i+1) ≤ 1) :=
    AtScale.and ⟨d,hd,fun _ _ _ h => h⟩ ⟨b.D,b.Done,fun _ _ _ h => h⟩
  obtain ⟨D,hD,tick⟩ := (clock.and l).and r.valid
  refine ⟨{
    B := B
    finite := T.plan.tests.finite J
    D := D
    Dge := hD
    C := C
    Cge := hC
    L := b.L
    Lge := coreL
    P := power b
    floor := depth P
    price := r.last P
    cutoff := fun n => P.cut (n-P.s)
    rates := fun n => ⟨r.last_ge P n,(P.positive.2.2.2 _).1⟩
    run := ?_
  }⟩
  intro σ pos cut
  have enough (q : Row) := tick _ _ (pos q) (cut q)
  obtain ⟨S,step⟩ := run σ pos (fun q => (enough q).1.1.2)
  let M (q : Row) (l : Word (HaefligerThurston.DimGroup dim)) := envelope F μ q.2 l
  refine ⟨fun q l => Aux P K b q.2 (σ q) (M q l),
    fun q l => Target P K b q.2 (σ q) (M q l),?_⟩
  intro q w count low _
  obtain ⟨⟨⟨e,_⟩,u⟩,p,a⟩ := enough q
  have mh (n : ℕ) : 0 ≤ M q w n := mul_nonneg
    (pow_nonneg (zero_le_one.trans (hF _)) _) (height_pos ..).le
  obtain ⟨valid,follows⟩ := prep q.2 (σ q) (pos q) e w count low
  have test := u.estimates mh
  have inside := step q _ mh J _ _ _ _ test (fun _ => target_inclusion)
  refine ⟨⟨_,_,_,inside,?_,follows⟩,u.fresh _,fun _ => target_inclusion,u.low _,?_⟩
  · intro y hy
    have inc (g : (HaefligerThurston.DimGroup dim)) (hg : Admitted μ (depth P) b.L q.2 (σ q) (M q w) g) :
        Aux P K b q.2 (σ q) (M q w) g :=
      test.legal T.plan.tests.pos g (admitted_base μ hL (pos q) u.chamber.cap mh hg)
    exact ⟨inc _ (valid y hy).1,inc _ (valid y hy).2⟩
  · intro n hn hx g hg
    exact r.high (P:=P) (l:=w) ⟨pos q,u.chamber.cap,one_le_height ..⟩ hn p a hx hg

end HaefligerThurston.Dimension
