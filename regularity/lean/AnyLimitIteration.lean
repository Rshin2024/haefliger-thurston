import AnyLimitReady

/-!
# A single-width program supplies all stages of the actual row process

The invariant includes the length and closed-word equality. These are
needed to invoke the program at every row, including within the
estimates that hold only eventually.
-/

noncomputable section
namespace HaefligerThurston.Dimension

variable {dim : ℕ}

open HaefligerThurston.Summation HaefligerThurston.Hopf.Rewrite
open HaefligerThurston.Rapid HaefligerThurston.Tame HaefligerThurston.RowRate
open HaefligerThurston.Post MeasureTheory Metric Filter
open HaefligerThurston

variable {μ : Measure (HaefligerThurston.DimSpace dim)} {m : ℕ} {g : (HaefligerThurston.DimGroup dim)} {n i k p B : ℕ} {C s t : ℝ}


namespace Program
variable [μ.IsAddHaarMeasure] (P : Program μ m)

theorem iteration (q : Rapid.Initial (HaefligerThurston.DimSpace dim) m) :
    ∃ u v, Nonempty (Iteration μ q (closedBall (0:(HaefligerThurston.DimSpace dim)) 2) P.B u v) := by
  obtain ⟨R,u,v,h,initial,bounded,start⟩ := P.initial q
  obtain ⟨A,N,step⟩ := P.run (sigma u) h.seed.positive h.size
  have stage (z : Row) (l : Word (HaefligerThurston.DimGroup dim)) (hl : P.Good u R z l) :=
    step z l hl.1 (h.inputs hl) hl.2.1
  refine ⟨u,v,⟨{
    P := P.P
    floor := P.floor
    valid := h.seed
    finite := P.finite
    initial := initial
    bounded := bounded
    good := P.Good u R
    start := start
    aux := A
    target := N
    grants := fun z l hl _ _ => (stage z l hl).1
    advances := ?_
    inside := ?_
    growth := ?_
    decay := ?_ }⟩⟩
  · intro z l hl w hw length val
    obtain ⟨_,principal,toA,_,high⟩ := stage z l hl
    refine ⟨length,val,?_,h.advance_height hl hw
      (fun g hg => high R h.large (h.cutoff z) g (toA g hg))⟩
    change RowIn (Principal (z.2+1) (sigma u (z.1,z.2+1))) w
    rw [sigma_succ,Prod.mk.eta]
    exact fun p hp => ⟨principal _ (hw p hp).1,principal _ (hw p hp).2⟩
  · intro z l hl g hg
    exact (show Inside g.val 2 from ((stage z l hl).2.2.2.1 g hg).1).fixes
  · intro r hr
    refine ⟨2*P.price r,P.double_price r,?_⟩
    filter_upwards [h.seed.little (P.rates r).2] with z hz
    intro l hl w hw
    obtain ⟨_,_,toA,_,high⟩ := stage z l hl
    exact increase (one_le_height ..) (h.seed.positive z) (h.seed.le_one z)
      (P.rates r).1 hw (fun g hg => high r hr hz g (toA g hg))
  · intro n
    obtain ⟨r,hr,e⟩ := h.late n
    refine ⟨r,hr,?_⟩
    filter_upwards [e] with z hz
    intro l hl bound g hg
    obtain ⟨_,_,_,low,high⟩ := stage z l hl
    exact hz.2 g _ (low g hg).1 (low g hg).2 bound (high r hr hz.1 g hg)

include P in
theorem rewritten (q : Rapid.Initial (HaefligerThurston.DimSpace dim) m) : Nonempty (Rewritten q (closedBall (0:(HaefligerThurston.DimSpace dim)) 2)) := by
  obtain ⟨_,_,⟨d⟩⟩ := P.iteration q
  exact d.written

end Program
end HaefligerThurston.Dimension
