import FourierVerticalDevelop
/-!
# Local inverse charts for the developed plot, natural restrictions and literal deck composition
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

open FiniteSlot
variable {f g : FinPlot ι n} {X Y Z : Stage ι I}


lemma align_deltas {x y : Space ι} (h : ∀ t, ∀ᶠ q : Point n × Space ι in 𝓝 (t,0),
    beat f t q.1 (x+q.2)=beat g t q.1 (y+q.2)) :
    Align f.val g.val x y := by
  intro t
  refine ⟨(f.val t)⁻¹ * Equiv.addRight (x-y) * g.val t,?_⟩
  filter_upwards [h t] with q w
  change _=(f.val t).symm (travel g.val t q.1 (y+q.2)+(x-y))
  apply (f.val t).eq_symm_apply.mpr
  change travel f.val t q.1 (x+q.2)=_
  exact (sub_add_cancel (travel f.val t q.1 (x+q.2)) (x+q.2)).symm.trans
    ((congrArg (·+(x+q.2)) w).trans (by unfold beat;abel))

lemma Develop.aligned (e : Develop X Y f g) (h : Link X Y) (k : Fits X f) (z : Space ι) :
    Align g.val f.val z (Graph.Sheet.change Y.anchor X.anchor z) := by
  obtain ⟨δ,d,u⟩ := e
  obtain ⟨ε,a,b⟩ := k.short
  apply align_deltas
  intro t
  filter_upwards [continuousAt_fst (p:=(t,(0:Space ι)))
      (Metric.ball_mem_nhds _ (lt_min d a)),
    continuousAt_snd (p:=(t,(0:Space ι))) (Metric.ball_mem_nhds _ (slack_pos X))] with q r s
  change dist q.1 t<min δ ε at r
  rw [dist_comm,lt_min_iff] at r
  change dist q.2 0<slack X at s
  rw [dist_zero_right] at s
  have v : ‖z+q.2-z‖≤2*slack X := by rw [add_sub_cancel_left];linarith [slack_pos X]
  rw [beat,u t _ r.1.le,advance,add_sub_cancel_right,(b t _ r.2.le).deck.transport h v,
    add_right_comm z q.2,←change_eq]

lemma Develop.fits (e : Develop X Y f g) (h : Link X Y) (k : Fits X f) : Fits Y g := by
  rintro x y ⟨j,l,rfl,c,u,r⟩
  let v := Graph.Sheet.change Y.anchor X.anchor x
  have b : hit X j.val X.gap v := (((show hit Y j.val Y.gap x from ⟨_,u,r⟩).left h).mono h.gap).change Y
  apply (e.aligned h k x).trans
  apply Align.trans _ (e.aligned h k _).symm
  change Align _ _ _ (Graph.Sheet.change _ _ (x+along j.val l))
  rw [change_along]
  exact k _ _ (b.line (h.reserve j.property) _)

lemma Develop.chain {u : FinPlot ι n} (e : Develop X Y f g) (k : Develop Y Z g u) :
    Develop X Z f u := by
  obtain ⟨δ,d,a⟩ := e
  obtain ⟨ε,c,b⟩ := k
  refine ⟨_,lt_min d c,fun s t h z => ?_⟩
  rw [b _ _ (le_min_iff.mp h).2,advance,beat,a _ _ (le_min_iff.mp h).1,advance,
    add_sub_cancel_right,Graph.Sheet.composite];rfl

lemma Develop.identity (X : Stage ι I) (f : FinPlot ι n) : Develop X X f f :=
  ⟨1,zero_lt_one,fun s t _ z => by
    rw [advance,Graph.Sheet.identity,beat,sub_add_cancel]⟩

lemma Develop.unit (X Y : Stage ι I) (n : ℕ) :
    Develop X Y (FiniteSlot.Plot.base : FinPlot ι n) FiniteSlot.Plot.base :=
  ⟨1,zero_lt_one,fun _ _ _ z => by
    rw [advance,beat,show travel (FiniteSlot.Plot.base : FinPlot ι n).val = fun _ _ z => z from rfl,
      sub_self,zero_add]⟩

lemma bary_bound (v : Fin (m+1)→Point n) (s t : Point m) :
    dist (bary v s) (bary v t) ≤ ‖interpolate v‖*dist s t := by
  rw [Subtype.dist_eq,Subtype.dist_eq,dist_eq_norm,dist_eq_norm]
  exact ((congrArg norm ((interpolate v).map_sub s.val t.val).symm).le).trans
    ((interpolate v).le_opNorm _)

lemma Develop.pull (e : Develop X Y f g) (v : Fin (m+1)→Point n) :
    Develop X Y (f.pull v) (g.pull v) := by
  obtain ⟨δ,d,a⟩ := e
  refine ⟨δ/(‖interpolate v‖+1),div_pos d (by positivity),fun s t k z => ?_⟩
  have h : dist (bary v s) (bary v t)≤δ := by
    apply (bary_bound v s t).trans
    linarith [(le_div_iff₀ (by positivity : 0<‖interpolate v‖+1)).mp k,dist_nonneg (x:=s) (y:=t)]
  apply sub_left_injective (b:=z)
  change beat (g.pull v) s t z=advance X Y (f.pull v) s t z-z
  rw [advance,add_sub_cancel_right,beat_pull,beat_pull,beat,a _ _ h,advance,add_sub_cancel_right]


end HaefligerThurston.Fourier.Vertical
