import ThinGLPositive

/-!
# Improving the weight of a finite pair of actual projected cycles

The ambient chains are unchanged by the improvement. The simultaneous
representatives of their finitely many labels are reinterpreted at
the stronger weight. No filling is required at that stronger weight.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal.Comparison
open Rapid Filter Real Set Metric AffinePlot Placement.Linear Refinement
open Assembly.Rates (Dominates)

variable {I E D P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {a b : Weight I} {u : Witness a} {v : Witness b} {n p : ℕ}

lemma varying_at {x : I → Point n → Diff E} (h : Varying u x)
    (e : ∀ᶠ i in cofinite, v.val i ≤ u.val i) : Varying v x := by
  obtain ⟨g,hg,he⟩ := h
  refine ⟨g,⟨hg.smooth,?_⟩,he⟩
  intro k
  obtain ⟨c,hc,hn⟩ := hg.norm k
  exact ⟨_,hc.relax e,hn⟩

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] in
lemma plot_at {x : I → Plot (D × P) n} (h : PlotOver u x) (e : v.val ≤ u.val) :
    PlotOver v x := by
  obtain ⟨R,hr,hR⟩ := h.supports
  exact ⟨varying_at h.smooth (Eventually.of_forall e),R,hr,fun i t =>
    fixes_le (hR i t) (box_le (e i) hr le_rfl)⟩

abbrev Values (I E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  I → (ordinary E).A

def values (x : I → Plot E n) : Values I E := fun i => Model.red (M:=ordinary E) (x i)

lemma read_red (x : Simplex a D P n) :
    (slots a D P).eval (Model.red (M:=family a D P) x) = values x.val :=
  funext (fun i => (Placement.Linear.evaluate a D P i).linear_red x)

lemma admissible {x : I → Plot (D × P) n} (h : PlotOver u x) :
    values x ∈ (slots a D P).Q.chain n :=
  ⟨_,Model.red_mem (⟨x,u,h⟩ : Simplex a D P n),read_red _⟩

lemma on_values {X : Type} [AddCommGroup X] {T : AddSubgroup X}
    {f : Values I (D × P) →+ X} {z : Values I (D × P)}
    (hz : z ∈ (slots a D P).Q.chain n)
    (h : ∀ x : Simplex a D P n, f (values x.val) ∈ T) : f z ∈ T := by
  obtain ⟨v,hv,rfl⟩ := hz
  apply map_of_span (f:=f.comp (slots a D P).eval) _ (show v ∈ (family a D P).grade n from hv)
  rintro _ ⟨x,rfl⟩
  rw [AddMonoidHom.comp_apply,read_red]
  exact h x

lemma better {z : Values I (D × P)} (hz : z ∈ (slots a D P).Q.chain n) :
    ∃ w : Witness a, ∀ b : Weight I, Dominates w.val b.val → z ∈ (slots b D P).Q.chain n := by
  classical
  obtain ⟨v,hv,rfl⟩ := hz
  obtain ⟨s,hs⟩ := grade_list (M:=family a D P) (n:=n) hv
  choose r hr using fun x : Simplex a D P n => x.property
  obtain ⟨w,hw⟩ := common s.toFinset r
  refine ⟨w,?_⟩
  intro b hb
  let w' : Witness b := ⟨w.val,w.nonneg,hb⟩
  apply map_of_span _ hs
  rintro _ ⟨x,hx,rfl⟩
  rw [read_red]
  exact admissible (plot_at (v:=w') (hr x) (hw x (List.mem_toFinset.mpr hx)))

lemma weaker (e : Dominates b.val a.val) {z : Values I (D × P)}
    (h : z ∈ (slots b D P).Q.chain n) : z ∈ (slots a D P).Q.chain n := by
  apply on_values (f:=AddMonoidHom.id _) h
  intro x
  obtain ⟨w,hw⟩ := x.property
  exact admissible (plot_at (v:=⟨w.val,w.nonneg,w.faster.trans e⟩) hw le_rfl)

def drop (e : Dominates b.val a.val) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    Assembly.ChainMap (slots b D P).Q (slots a D P).Q where
  f := AddMonoidHom.id _
  grade _ _ hz := weaker e hz
  commute _ _ _ := rfl

theorem better_pair (x y : (slots a D P).Q.cycles p) :
    ∃ (b : Weight I) (e : Dominates b.val a.val) (u v : (slots b D P).Q.cycles p),
      (drop e D P).cyc p u = x ∧ (drop e D P).cyc p v = y := by
  obtain ⟨r,hr⟩ := better x.property.1
  obtain ⟨s,hs⟩ := better y.property.1
  obtain ⟨b,⟨V⟩,hb⟩ := insert_gap (r.meet s)
  have he : Dominates b.val a.val := V.fast.trans V.collar.faster
  have h₁ : Dominates r.val b.val :=
    fun M hp => (hb M hp).mono (fun i hi => hi.trans (r.left s i))
  have h₂ : Dominates s.val b.val :=
    fun M hp => (hb M hp).mono (fun i hi => hi.trans (r.right s i))
  exact ⟨b,he,⟨x.val,hr b h₁,x.property.2⟩,⟨y.val,hs b h₂,y.property.2⟩,rfl,rfl⟩

end HaefligerThurston.ThinArray.Internal.Comparison
