import DevelopmentActor

/-! The terms of the actual retained matrix are controlled. -/
noncomputable section
namespace HaefligerThurston.Development
open Smooth Fourier AffinePlot AffinePlot.Sheets
open Refinement Refinement.Tuples Diagram
open scoped Classical Diagram
variable {ι X Y I : Type} [Fintype ι] {n m r : ℕ}

open Paths Fourier.Tower
open Finsupp (single)
variable {J : Type} [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {ν : J} {t a : ℕ} {R : Gauge.Rates}
  {x : Normal (Actual ι)} (Z : Run τ L ν t R m a x)

lemma expansion (q u : Z.Key) : Z.matrix.row q u =
    ∑ v ∈ (Z.events q).support, if v.1=u then
      Z.events q v • (Manual.letters ι).atom v.2 else 0 := by
  let W := Events.regular (shape (Graph.act ι))
  have e := Events.events (Manual.letters ι) W Z.visible q 1
  rw [Left.run_single,add_right_inj] at e
  have k := DFunLike.congr_fun e u
  rw [Left.attach_apply,Finsupp.finsetSum_apply] at k
  change Z.matrix.row q u * 1 = _ at k
  rw [mul_one] at k
  refine k.trans ?_
  apply Finset.sum_congr rfl
  intro v _
  rw [Finsupp.smul_apply,Finsupp.single_apply]
  change _ • (if v.1=u then _ * (1:Original ι) else 0) = _
  split
  · rw [mul_one];rfl
  · rw [smul_zero]

lemma letter (h : Offer.Ready Q.d t) {q : Z.Key} (hq : q∈Z.carrier)
    (v : Z.Key × Manual.Symbol ι) (hv : v∈(Z.events q).support) :
    (Manual.letters ι).atom v.2 ∈ controlled ι := by
  have hg := Run.member_eligible hq
  obtain ⟨_,_,w,k⟩ := hg.moves hv
  have c := hg.bound
  obtain ⟨F,g,_,e,r⟩ := Offer.word (by omega) h w
  rw [e]
  exact actor r (Offer.small h _).1

theorem retained (h : Offer.Ready Q.d t) : Controlled Z.closes_matrix.trim := by
  intro q u
  by_cases e : q ∈ Z.carrier
  · rw [Z.closes_matrix.row_eq e,expansion]
    apply sum_mem
    intro v hv
    split
    · exact AddSubgroup.zsmul_mem _ (letter Z h e v hv) _
    exact AddSubgroup.zero_mem _
  rw [Z.closes_matrix.row_empty e]
  exact AddSubgroup.zero_mem _

def lifted (h : Offer.Ready Q.d t) := matrix (retained Z h)

lemma lifted_row (h : Offer.Ready Q.d t) (q u : Z.Key) (hq : q∈Z.carrier) :
    (lifted Z h).row q u = lift ι (Z.matrix.row q u) := by
  change column (Z.closes_matrix.trim.row q) u = _
  rw [entry,Z.closes_matrix.row_eq hq]

end HaefligerThurston.Development
