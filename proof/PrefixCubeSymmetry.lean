import PrefixCubeBound
/-!
# Exact preservation of translation symmetries

No choice of Fourier basis or representative is made for individual
maps. The periodic chart here uses lifts on the universal cover.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Torus
open MeasureTheory Smooth Phase Finset
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : ℝ}
  {F g : Field ι} {v : Space ι}

def Invariant (v : Space ι) (F : Field ι) := ∀ x, F (v+x) = F x
def Commutes (v : Space ι) (g : Field ι) := ∀ x, g (v+x) = v+g x

structure Chart (g : Field ι) : Prop where
  continuous : Continuous g
  deck : ∀ v : Lattice (standard ι), Commutes v.val g

omit [DecidableEq ι] in
lemma Chart.identity (ι : Type) [Fintype ι] : Chart (id:Field ι) :=
  ⟨continuous_id,fun _ _ => rfl⟩

omit [DecidableEq ι] in
lemma Regular.chart (h : Regular F) : Chart (omega F) :=
  ⟨(h.atTime 1).continuous,fun v => h.shift _ (h.per v) 1⟩

lemma modes_invariant (hp : Periodic (standard ι) F) (h : Invariant v F)
    (i : ι) (k : ι → ℤ) :
    char (freq k) v * modes F i k = modes F i k := by
  have he : Periodic (standard ι) (col F i) := fun w x => congrArg (cproj i) (hp w x)
  rw [modes,←coeff_translate he]
  exact congrArg (fun f => coeff f k) (funext fun x => congrArg (cproj i) (h x))

lemma invariant_of_modes (hf : Regular F)
    (h : ∀ i k, char (freq k) v * modes F i k = modes F i k) : Invariant v F := by
  intro x;ext i
  have hc := col_cont hf.smooth.continuous i
  have hp := col_per hf i
  have ha : Continuous (fun y => col F i (v+y)) := hc.comp (continuous_const.add continuous_id)
  have hb : Periodic (standard ι) (fun y => col F i (v+y)) := by
    intro w y;dsimp only;rw [add_left_comm,hp w]
  have he := coeff_unique ha hc hb hp (fun k => (coeff_translate hp v k).trans (h i k))
  exact Complex.ofReal_injective (congrFun he x)

lemma select_invariant (L : ℝ) (hp : Periodic (standard ι) F) (h : Invariant v F) :
    Invariant v (select L F) := by
  apply invariant_of_modes (synth_regular L _)
  intro i k
  change char (freq k) v * modes (select L F) i k = modes (select L F) i k
  rw [select_modes]
  split
  · exact modes_invariant hp h i k
  · rw [mul_zero]

end HaefligerThurston.Prefix.Torus
