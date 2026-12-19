import PathsFrameNorm

/-!
# Uniform physical frame data on every actual occupied slot

The left endpoint of the stage window gives a common compression
witness. At every site of the slot the frame preserves all reserved
coordinates, fixes their span, and contracts a nonzero block by at
least this log level.
-/

noncomputable section
namespace HaefligerThurston.Paths
open Fourier Fourier.Tower Smooth Sheets Assembly.Prism Assembly.Frame
open Refinement Refinement.Tuples
open scoped Classical Diagram RealInnerProductSpace

lemma Motion.permitted {I J K A : Type} [Ring A] {D : Wall.DGA A} {L : Wall.Shape D}
    {E : Alphabet L K} {n r : ℕ} {T : Motion E I n r} {π : J → I} {p : Key J K}
    (h : T.flies π p) {P : I → Prop} (start : P (π p.1))
    (active : ∀ i j k, T.edge i j k → P i → P j) :
    ∀ x ∈ vertices p, P (π x) := by
  obtain ⟨i,l⟩ := p
  induction l generalizing i with
  | nil => intro x hx;obtain rfl := List.mem_singleton.mp hx;exact start
  | cons t l ih =>
    obtain ⟨k,j⟩ := t
    obtain ⟨b,g⟩ := (T.step_iff π i k (j,l)).mp h
    intro x hx
    rcases List.mem_cons.mp hx with rfl|v
    · exact start
    exact ih j g (active _ _ _ b start) _ v

namespace Run.Slot
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {ν : J} {t m a : ℕ} {R : Gauge.Rates}
  {x : Normal (Actual ι)} {Z : Run τ L ν t R m a x}
  (u : Z.Slot)

def windowSize (p : ℕ) := 2*(p+1)
def low := L.weight.val (ν,u.stage-windowSize Q.d)
def high := L.weight.val (ν,u.stage+windowSize Q.d)

def axisSpace := Spectrum.block u.site

lemma geometry :
    ∃ (xs : List Z.source.matrix.Index) (lo hi : ℝ), xs.length ≤ Q.d+2 ∧
      u.low ≤ lo ∧ hi ≤ u.high ∧
      Ordered (Spectrum.EdgeData (Launch.space Z.source.chart) xs lo hi)
        (vertices u.key.2) := by
  let s := Adjust.levels τ L ν
  let lev := s.levels Z.source.matrix.stage
  have cfg := Launch.frame_data Z.source.chart s Z.dimension
  obtain ⟨p,_,_,d,r,wit⟩ := (Manual.letters ι).witness_geometry cfg u.valid.legal.2.2
  have w := r u.site List.mem_cons_self
  change Near (1*(Q.d+1)) (Z.source.matrix.stage p.1)
    (Z.source.matrix.stage u.owner) at w
  rw [u.time,Near] at w
  refine ⟨vertices p,↑(lev.low (Q.d+1) p.1),↑(lev.high (Q.d+1) p.1),?_,?_,?_,wit⟩
  · rw [vertices,List.length_cons,List.length_map];omega
  · apply L.monotone (growth Q) ν
    change u.stage-windowSize Q.d ≤ Z.source.matrix.stage p.1-1*(Q.d+1)
    unfold windowSize;omega
  apply L.monotone (growth Q) ν
  change Z.source.matrix.stage p.1+1*(Q.d+1) ≤ u.stage+windowSize Q.d
  unfold windowSize;omega

lemma placed {y : Z.Site} (h : y∈vertices u.key.2) :
    Launch.space Z.source.chart y.owner = (Z.source.chart.label y.owner).directions :=
  ite_eq_left (Motion.permitted u.valid.route u.valid.permit
    ((Launch.book Z.source.chart Z.source.flags).edge_permit Z.source.gate) y h)

lemma nonzero : u.axisSpace ≠ ⊥ := by
  obtain ⟨_,_,_,_,_,_,v⟩ := u.geometry
  exact (v.same u.site List.mem_cons_self).start.nonzero
    (Launch.frame_data Z.source.chart (Adjust.levels τ L ν) Z.dimension).available

lemma allowed : u.axisSpace ≤ u.label.directions := by
  obtain ⟨_,_,_,_,_,_,v⟩ := u.geometry
  have a := (v.same u.site List.mem_cons_self).start.allowed
  rw [u.placed (y:=u.site) List.mem_cons_self] at a
  exact a

lemma preserves {y : Z.Site} (h : y∈vertices u.key.2) :
    Fourier.Slot.Preserves (Spectrum.frame y) ((Z.source.chart.label y.owner).reserved:Set ι) := by
  obtain ⟨_,_,_,_,_,_,v⟩ := u.geometry
  have a := (v.same y h).start
  constructor
  · intro i e z
    have g := (a.motion z).2
    rw [u.placed h] at g
    have t := (Z.source.chart.label y.owner).coordinate g i e
    rw [PiLp.sub_apply,sub_eq_zero] at t
    exact t
  intro z e
  apply a.fixed
  intro w hw
  rw [u.placed h] at hw
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases g : i ∈ (Z.source.chart.label y.owner).reserved
  · rw [(Z.source.chart.label y.owner).coordinate hw i g,inner_zero_right]
  rw [e i g,inner_zero_left]

lemma contraction {y : Z.Site} (h : y∈vertices u.key.2) :
    ‖(Spectrum.frame y).toContinuousLinearMap‖ ≤ 1 ∧
      ‖(Spectrum.frame y).symm.toContinuousLinearMap‖ ≤ Real.exp u.high ∧
      u.low ≤ Spectrum.lambda y := by
  obtain ⟨_,_,_,_,l,r,v⟩ := u.geometry
  have a := (v.same y h).start
  exact ⟨a.contraction,a.reverse_cost.trans (Real.exp_le_exp.mpr r),l.trans a.level⟩

lemma comparable : u.high ≤ Weight.factor b ^ (2*windowSize Q.d) * u.low :=
  (L.monotone (growth Q) ν (show u.stage+windowSize Q.d ≤
    u.stage-windowSize Q.d+2*windowSize Q.d by omega)).trans
      (Weight.later L (growth Q) (ν,u.stage-windowSize Q.d) _)

lemma direction (v : Space ι) (e : v∈u.axisSpace) (z : Space ι) :
    ⟪v,Spectrum.frame u.site z⟫ = Real.exp (-Spectrum.lambda u.site)*⟪v,z⟫ := by
  obtain ⟨_,_,_,_,_,_,b⟩ := u.geometry
  exact (b.same u.site List.mem_cons_self).start.direction e z

end Run.Slot
end HaefligerThurston.Paths
