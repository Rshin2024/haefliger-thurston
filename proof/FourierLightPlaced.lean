import FourierSeedUniform
import AffinePlotPeriodicInput
/-!
# Controlled ordinary bar representatives in the genuine torus action
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real Smooth AffinePlot.Sheets Prefix Prefix.Graded Prefix.Torus
open scoped Classical Topology ContDiff
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {t : Bootstrap.Parameters} {Q : Round.Plan ι t}
    {i r n k K : ℕ} {g : Lifts ι} {ε d : ℝ}

namespace Light
open AffinePlot AffinePlot.Stairs
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {A W T : ℝ} {p m b N : ℕ}


/-- The range-valued form of the actual periodic extension. -/
def inclusion (ι : Type) [Fintype ι] : Pieces ι →* Actual ι :=
  (torus ι).ρ.comp AffinePlot.Sheets.extend

omit [DecidableEq ι] [Nonempty ι] in
lemma injective (ι : Type) [Fintype ι] : Function.Injective (inclusion ι) :=
  fun _ _ h => extendTorus_injective ι (congrArg Subtype.val h)

omit [DecidableEq ι] [Nonempty ι] in
lemma placed_lift {u : Fin (n+1)→Actual ι} (h : Placed (inclusion ι) r (exp (-A*T)) u)
    (e : exp (-A*T)≤1/4) :
    ∃ x, Seed.simplex (Seed.source ι A T r) n x ∧ (translations _).q x=bar u := by
  obtain ⟨v,hv,rfl⟩ := h
  let a := AffinePlot.Sheets.extend ∘ v
  have p : Placed AffinePlot.Sheets.extend r (exp (-A*T)) a := ⟨v,hv,rfl⟩
  refine ⟨_,⟨List.ofFn a,List.length_ofFn,?_,rfl⟩,?_⟩
  · intro g hg f hf
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
    have w := p.size i j
    exact ⟨(Tame.gauge_mono _ (le_max_right _ _)).trans w,
      ((Tame.gauge_mono _ (le_max_left _ _)).trans w).trans (e.trans (by norm_num))⟩
  · rw [List.map_ofFn];rfl

omit [DecidableEq ι] [Nonempty ι] in
lemma realize {z : Bar (Actual ι)}
    (h : Built (bar (n:=n)) (Placed (inclusion ι) r (exp (-A*T))) m z)
    (e : exp (-A*T)≤1/4) :
    ∃ x, Terms (Seed.simplex (Seed.source ι A T r) n) m x ∧ (translations _).q x=z := by
  induction h with
  | zero => exact ⟨0,.zero,map_zero _⟩
  | atom hv =>
    obtain ⟨x,u,v⟩ := placed_lift hv e
    exact ⟨_,.single u,v⟩
  | neg _ ih =>
    obtain ⟨x,u,v⟩ := ih
    exact ⟨_,.neg u,by rw [map_neg,v]⟩
  | add _ _ ih ik =>
    obtain ⟨x,u,v⟩ := ih
    obtain ⟨y,t,b⟩ := ik
    exact ⟨_,.add u t,by rw [map_add,v,b]⟩
  | le _ h ih =>
    obtain ⟨x,u,v⟩ := ih
    exact ⟨_,.enlarge u h,v⟩

structure Origin (v : Chain (Space ι) (p+1)) (r : ℕ) (A W T : ℝ) where
  m : ℕ
  x : Normal (Actual ι)
  placed : PlacedCycle (inclusion ι) (p+1) r A W T ((translations _).q x)
  cost : (m:ℝ)≤exp (W*T)
  terms : Terms (Seed.simplex (Seed.source ι A T r) (p+1)) m x
  chain : Chain (Space ι) (p+2)
  recovers : differential (p+1) chain =
    liftBar (p+1) (AffinePlot.Stairs.send (undo (inclusion ι)) ((translations _).q x)) - v

variable {v : Chain (Space ι) (p+1)}
omit [DecidableEq ι] [Nonempty ι] in
lemma Origin.cycle (u : Origin v r A W T) : (translations _).q (Tuples.d _ u.x) = 0 :=
  u.placed.cycle

omit [DecidableEq ι] [Nonempty ι] in
theorem ordinary (hv : differential p v=0) (hA : 0<A)
    (hW : 2*((p+1:ℕ):ℝ)*A<W) (r : ℕ) :
    ∀ᶠ T : ℝ in atTop, Nonempty (Origin v r A W T) := by
  filter_upwards [placed_input (injective ι) v hv hA hW r] with T h
  obtain ⟨z,hz,y,hy⟩ := h
  obtain ⟨m,hm,hl⟩ := hz.count
  obtain ⟨x,hx,rfl⟩ := realize hl hz.small
  exact ⟨m,x,hz,hm,hx,y,hy⟩

end Light

end HaefligerThurston.Fourier.Tower
