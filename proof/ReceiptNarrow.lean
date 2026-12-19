import ReceiptSmooth

/-! Uniform strip support in a freely chosen aligned frame. -/
noncomputable section
namespace HaefligerThurston.Receipt
open Rapid Filter Real Set Metric ThinArray ThinArray.Internal
open scoped Classical ContDiff RealInnerProductSpace
open Smooth Fourier Fourier.Slot Fourier.Vertical Motion
open Placement.Linear (ordinary linearMap changed slots family readSlots)
variable {ι I F : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {X Y : Stage ι I} {q q' : Charts I (Space ι) F}
  {a : Weight I} {n p r : ℕ} {u : X.allowed}

open ThinArray.Slit

omit [Nonempty ι] [DecidableEq ι] in
lemma radius (X : Stage ι I) (b : ℝ) : ∃ R : ℝ, 0≤R ∧
    ∀ z, ‖Boxes.frame X.tag z‖ ≤ b → ‖z‖ ≤ R := by
  let L := (Boxes.split X.reserved).symm
  let v := Boxes.offset X.anchor X.reserved
  refine ⟨‖L.toContinuousLinearMap‖*(|b|+‖v‖),by positivity,?_⟩
  intro z h
  have e : L (Boxes.frame X.tag z-v) = z := (Boxes.frame X.tag).symm_apply_apply _
  exact (congrArg norm e.symm).le.trans ((L.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans <|
      add_le_add_left (h.trans (le_abs_self _)) _) (norm_nonneg _)))

omit [FiniteDimensional ℝ F] [Nonempty ι] in
lemma normal_size (h : Aligned q u.val.axis) (i : I) (z : Space ι) :
    ‖(q.frame i z).1‖ = ‖((X.coordinates u).e i (Boxes.frame X.tag z)).1‖ := by
  change ‖q.normal i z‖ = ‖((Boxes.views X.index u.val).e i
    (Boxes.chart X.anchor X.reserved z)).1‖
  rw [Boxes.observe,h.normal]
  rcases h.axis i with e|e
  · rw [e]
  · rw [e,inner_neg_left,norm_neg]

omit [FiniteDimensional ℝ F] in
lemma narrow (h : Aligned q u.val.axis) {x : X.Entry a n}
    (hx : (X.directionTest a u).active.fits x)
    {f : I → AffinePlot.Plot (Space ι) n} (g : ∀ i, FiniteSlot.ofCompact (f i) = x.slot i) :
    ∃ w : Witness a, ∃ R : ℝ, 0≤R ∧ ∀ᶠ i in cofinite, ∀ t,
      Fixes (box ℝ F (w.val i) R) ((changed (q.frame i) (f i)).val t) := by
  have j : Boxes.represent x.germ x.slot := x.rep
  obtain ⟨w,r,hr,e⟩ := Boxes.compare j (Boxes.base a X.tag n) ((X.direction_iff a u x).mp hx).1
  obtain ⟨b,b₀,b₁⟩ := radius X (r+1)
  refine ⟨w,max (r+1) (q.C*b),(add_nonneg hr zero_le_one).trans (le_max_left ..),?_⟩
  filter_upwards [e] with i k
  intro t
  change Fixes _ (linearChange (q.frame i) ((f i).val t))
  apply fixes_linear (U:={z | Rapid.act ((f i).val t) z ≠ z}) _ (fun _ a => not_not.mp a)
  intro z hz
  have l : (x.slot i).val t z ≠ FiniteSlot.Plot.base.val t z := by rw [←g];exact hz
  have m := X.cells.inner X.coordinates u (Boxes.room_bound I X.tag) X.centered ∅ w hr i (k t z l)
  rw [box_iff,normal_size h]
  refine ⟨?_,(norm_snd_le _).trans ?_⟩
  · rcases m.2.2 with g|⟨y,hy,_⟩
    · exact g.trans (mul_le_mul_of_nonneg_left (le_max_left ..) (exp_pos _).le)
    · exact absurd hy (Finset.notMem_empty _)
  · exact ((q.frame i).toContinuousLinearMap.le_of_opNorm_le (q.out i) z).trans
      ((mul_le_mul_of_nonneg_left (b₁ _ m.1) q.nn).trans (le_max_right ..))

omit [FiniteDimensional ℝ F] in
theorem simplex (h : Aligned q u.val.axis) {x : X.Entry a n}
    (hx : (X.directionTest a u).active.fits x)
    {f : I → AffinePlot.Plot (Space ι) n} (g : ∀ i, FiniteSlot.ofCompact (f i) = x.slot i) :
    ∃ w : Witness a, PlotOver w (fun i => changed (q.frame i) (f i)) := by
  obtain ⟨w,b⟩ := varied q g
  obtain ⟨v,R,hr,hR⟩ := narrow h hx g
  refine ⟨w.meet v,plot_from_tail (Extension.relax b (w.left v)) hr ?_⟩
  filter_upwards [hR] with i k
  exact fun t => fixes_le (k t) (box_le (w.right v i) hr le_rfl)

end HaefligerThurston.Receipt
