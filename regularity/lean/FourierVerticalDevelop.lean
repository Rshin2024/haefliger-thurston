import FourierVerticalSquare
/-!
# Integrating an arbitrary finite exceptional plot after a piecewise deck change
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

theorem increments [Nonempty ι] (h : Link X Y) (d : Window X f δ) :
    ∃ ε : ℝ, 0<ε ∧ ∀ s t : Tick, dist s t≤ε → 2*|s.val-t.val|≤δ ∧
    ∃ u : Point n→Equiv.Perm (Space ι), Valid u ∧
      ∀ p z, u p z=advance X Y f (route s p) (route t p) z := by
  obtain ⟨C,c,a⟩ := Radial.slices f
  let q := choice h n
  have m : 0 < q.cost 1 * C := mul_pos (q.pos 1) c
  refine ⟨min (δ/2) ((1/2)/(q.cost 1*C)),
    lt_min (_root_.half_pos d.pos) (div_pos (by norm_num) m),fun s t v => ?_⟩
  rw [Subtype.dist_eq,Real.dist_eq] at v
  have l : 2*|s.val-t.val|≤δ := by linarith [(le_min_iff.mp v).1]
  obtain ⟨U,b,r,e⟩ := a s t
  have hb : Bounded (q.op U) := Bounded.of_size (q.smooth _ b.smooth) (by
    intro j
    obtain ⟨x,u⟩ := b.size j
    exact ⟨_,q.size _ b.smooth j x u⟩)
  have hr : Rapid.Size (q.op U) 1 (1/2) := by
    apply Gauge.resize (q.size _ b.smooth 1 _ r) le_rfl
    rw [←mul_assoc,mul_comm]
    exact (le_div_iff₀ m).mp (le_min_iff.mp v).2
  obtain ⟨u,k,g⟩ := realized hb hr
  refine ⟨l,u,k,fun p z => ?_⟩
  have o : Deckwise X (slack X) (fun z => U (p.val,z)) := by
    rw [show (fun z => U (p.val,z))=beat f (route s p) (route t p) from funext (e p)]
    exact (d.close _ _ ((route_short s t p).trans l)).deck.mono (by linarith [slack_pos X])
  rw [g,choice_eq h p.val o,e];rfl

theorem throughout [Nonempty ι] (h : Link X Y) (d : Window X f δ) (s : Tick) :
    ∃ g, Trace X Y f δ s g := by
  obtain ⟨ε,he,a⟩ := increments h d
  let P := fun t : Tick => ∃ g, Trace X Y f δ t g
  have step (s t : Tick) (k : dist s t≤ε) : P t → P s := by
    obtain ⟨l,u,v,e⟩ := a s t k
    rintro ⟨g,b⟩
    exact Trace.move h d l b v e
  have c : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    filter_upwards [Metric.ball_mem_nhds t he] with s b
    have v := (Metric.mem_ball.mp b).le
    exact propext ⟨step t s ((dist_comm ..).le.trans v),step _ _ v⟩
  change P s
  rw [c.apply_eq_of_preconnectedSpace s 0]
  exact ⟨_,Trace.base X Y f δ⟩

/-- The defining short-time equation, uniform on the full simplex and in space. -/
def Develop (X Y : Stage ι I) (f g : FinPlot ι n) :=
  ∃ δ : ℝ, 0<δ ∧ ∀ s t, dist s t≤δ → ∀ z, travel g.val s t z=advance X Y f s t z

theorem develop [Nonempty ι] (h : Link X Y) (k : Fits X f) :
    ∃ g, Develop X Y f g := by
  obtain ⟨δ,d,r⟩ := k.short
  obtain ⟨g,b⟩ := throughout h (show Window X f δ from ⟨d,r⟩) 1
  exact ⟨g,δ,d,fun s t u z => by simpa only [route_end] using b s t u z⟩

lemma same_plot {g g' : FinPlot ι n} (d : 0<δ)
    (h : ∀ s t, dist s t≤δ → ∀ z, travel g.val s t z=travel g'.val s t z) : g=g' := by
  let q := fun s => (g'.val s)⁻¹*g.val s
  have c : IsLocallyConstant q := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    filter_upwards [Metric.ball_mem_nhds t d] with s b
    apply Equiv.ext
    intro z
    have v := h s t (Metric.mem_ball.mp b).le (g.val t z)
    rw [travel,Equiv.symm_apply_apply] at v
    exact (g'.val s).symm_apply_eq.mpr v
  have : PreconnectedSpace (Point n) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_stdSimplex ℝ (Fin (n+1))).isPreconnected
  apply FiniteSlot.Plot.ext
  intro s
  have v := c.apply_eq_of_preconnectedSpace s (AffinePlot.last n)
  unfold q at v
  rw [g.based,g'.based,inv_one,one_mul] at v
  exact inv_mul_eq_one.mp v |>.symm

lemma Develop.unique {g' : FinPlot ι n} (u : Develop X Y f g) (v : Develop X Y f g') : g=g' := by
  obtain ⟨δ,d,a⟩ := u
  obtain ⟨ε,e,b⟩ := v
  exact same_plot (lt_min d e) (fun s t h z =>
    (a s t (le_min_iff.mp h).1 z).trans (b s t (le_min_iff.mp h).2 z).symm)

def changePlot [Nonempty ι] (h : Link X Y) (k : Fits X f) := (develop h k).choose
lemma developed [Nonempty ι] (h : Link X Y) (k : Fits X f) :
    Develop X Y f (changePlot h k) := (develop h k).choose_spec


end HaefligerThurston.Fourier.Vertical
