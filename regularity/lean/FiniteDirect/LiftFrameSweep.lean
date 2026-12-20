import FiniteDirect.Order
import FiniteDirect.LiftFrameMove
import Mathlib.Topology.UrysohnsLemma

/-!
# Frame transport over one short time interval

Use a finite spatial cover with a cut valid over each patch for
the entire time interval. A continuous cutoff advances time to the
right endpoint on a smaller closed patch. Points already there stay there.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.LiftFrame
open scoped Topology unitInterval Classical
open Set Metric Filter
variable {X : Type} [MetricSpace X] {n : ℕ}

omit [FiniteDirect.Regularity] in
private lemma bump (x : X) {δ : ℝ} (hd : 0 < δ) :
    ∃ f : C(X,I), (∀ y, dist y x ≤ δ/4 → f y = 1) ∧
      ∀ y, δ/2 ≤ dist y x → f y = 0 := by
  have d : Disjoint (ball x (δ/2))ᶜ (closedBall x (δ/4)) := by
    apply Set.disjoint_left.mpr
    exact fun _ h k => h (mem_ball.mpr ((mem_closedBall.mp k).trans_lt (by linarith)))
  obtain ⟨f,h,g,e⟩ := exists_continuous_zero_one_of_isClosed isOpen_ball.isClosed_compl
    isClosed_closedBall d
  exact ⟨⟨fun y => ⟨f y,e y⟩,f.continuous.subtype_mk _⟩,
    fun y hy => Subtype.ext (g (mem_closedBall.mpr hy)),
    fun y hy => Subtype.ext (h (fun k => hy.not_gt (mem_ball.mp k)))⟩

variable {H : X × I → BGL n} {A : Set X} {a b : I} {δ : ℝ}
    (hc : Continuous H) (fixed : ∀ x ∈ A, ∀ s t : I, H (x,s) = H (x,t))
    (ab : a ≤ b) (hd : 0 < δ)
    (live : ∀ x : X, ∃ r : ℝ, ∀ y : X, dist y x < δ →
      ∀ s ∈ Icc a b, active r (H (y,s)))
    (ha : Ready A (fun x => H (x,a)))

include hc fixed ab hd live ha

omit [FiniteDirect.Regularity] in
private lemma cover_step (T : Finset X) :
    ∃ f : C(X,I), (∀ y, f y ∈ Icc a b) ∧
      (∀ x ∈ T, ∀ y, dist y x ≤ δ/4 → f y = b) ∧ Ready A (fun y => H (y,f y)) := by
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨ContinuousMap.const _ a,fun _ => ⟨le_rfl,ab⟩,by simp,ha⟩
  | @insert x T _ ih =>
    obtain ⟨f,hf,done,h⟩ := ih
    obtain ⟨u,hu,ku⟩ := bump x hd
    let g : C(X,I) := ⟨fun y => Icc.convexComb (f y) b (u y),
      Icc.continuous_convexComb_prod.comp
        (f.continuous.prodMk (continuous_const.prodMk u.continuous))⟩
    have hg (y : X) : g y ∈ Icc a b :=
      ⟨(hf y).1.trans (Icc.le_convexComb (hf y).2 _),Icc.convexComb_le (hf y).2 _⟩
    obtain ⟨r,hr⟩ := live x
    refine ⟨g,hg,?_,Ready.move (r:=r) h (hc.comp (continuous_id.prodMk f.continuous))
      (hc.comp (continuous_id.prodMk g.continuous)) ?_ (fun y hy => fixed y hy _ _)⟩
    · intro z hz y hy
      change Icc.convexComb (f y) b (u y) = b
      rcases Finset.mem_insert.mp hz with rfl|e
      · rw [hu y hy,Icc.convexComb_one]
      rw [done z e y hy,Icc.convexComb_eq]
    intro y
    rcases lt_or_ge (dist y x) δ with k|k
    · exact .inl ⟨hr y k _ (hf y),hr y k _ (hg y)⟩
    right
    have h₀ : δ/2 < dist y x := by linarith
    have c : Continuous (fun z : X => dist z x) := continuous_id.dist continuous_const
    filter_upwards [(isOpen_lt continuous_const c).mem_nhds (x:=y) h₀] with z hz
    change H (z,f z) = H (z,Icc.convexComb (f z) b (u z))
    rw [ku z (le_of_lt hz),Icc.convexComb_zero]

omit [FiniteDirect.Regularity] in
lemma sweep [CompactSpace X] : Ready A (fun x => H (x,b)) := by
  have all : Set.univ ⊆ ⋃ x : X, ball x (δ/4) := by
    intro y _
    exact mem_iUnion.mpr ⟨y,mem_ball_self (by positivity)⟩
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover _ (fun _ => isOpen_ball) all
  obtain ⟨f,_,done,h⟩ := cover_step hc fixed ab hd live ha T
  have eq : (fun y => H (y,f y)) = fun y => H (y,b) := by
    funext y
    obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp (hT (mem_univ y))
    rw [done x hx y (mem_ball.mp hy).le]
  exact eq ▸ h

end FiniteOrderTools.FiniteGerms.LiftFrame
