import FiniteDirect.RankOneGuide

/-!
# Loop criterion using continuous local path choices

A loop is factored through a compact metric quotient of the interval.
Use this quotient before taking a free homotopy so its two end values
stay equal throughout. The explicit cubic parametrization is injective
except for these endpoints.
-/
noncomputable section
namespace FiniteOrderTools.FiniteGerms.RankOne
open scoped Topology unitInterval
open Set

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {o : Y} {f : C(X,Y)}

theorem Guided.loop (h : Guided o f) {x : X} (a : Path x x) :
    (a.map f.continuous).Homotopic (Path.refl (f x)) := by
  obtain ⟨p,hp⟩ := h
  choose U hu hx q hq d using hp
  have c : univ ⊆ ⋃ y, a ⁻¹' U y := fun t _ => mem_iUnion.mpr ⟨a t,hx _⟩
  obtain ⟨t,h₀,mono,⟨N,hN⟩,s⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun y => (hu y).preimage a.continuous) c
  have all (n : ℕ) : (follow f a p 0).Homotopic (follow f a p (t n)) := by
    induction n with
    | zero => rw [h₀]
    | succ n ih =>
      obtain ⟨y,hy⟩ := s n
      exact ih.trans (follow_segment f a p (q y) (hq y) (d y) (mono (Nat.le_succ n)) hy)
  have e := all N
  rw [hN N le_rfl,follow_zero,follow_one] at e
  exact cancel_left _ e

def cubic (t : I) : ℝ × ℝ :=
  (t.val*(1-t.val), t.val*(t.val*(1-t.val)))

lemma cubic_cont : Continuous cubic := by unfold cubic; fun_prop

abbrev LoopSpace := Set.range cubic

instance loop_compact : CompactSpace LoopSpace := isCompact_iff_compactSpace.mp
  (isCompact_range cubic_cont)

def trace : C(I,LoopSpace) := ⟨Set.rangeFactorization cubic,cubic_cont.rangeFactorization⟩

lemma trace_closed : trace 0 = trace 1 := by
  apply Subtype.ext
  change cubic 0 = cubic 1
  simp [cubic]

lemma trace_lift {x : Y} (p : Path x x) :
    ∃ g : C(LoopSpace,Y), ∀ t, g (trace t) = p t := by
  have equal (s t) (e : trace s = trace t) : p s = p t := by
    have he : cubic s = cubic t := congrArg Subtype.val e
    have e₁ := congrArg Prod.fst he
    have e₂ := congrArg Prod.snd he
    change s.val*(1-s.val)=t.val*(1-t.val) at e₁
    change s.val*(s.val*(1-s.val))=t.val*(t.val*(1-t.val)) at e₂
    rw [←e₁] at e₂
    have zero (a : I) (ha : a.val*(1-a.val)=0) : p a = x := by
      rcases mul_eq_zero.mp ha with h|h
      · rw [show a=0 from Subtype.ext h,p.source]
      rw [show a=1 from Subtype.ext (sub_eq_zero.mp h).symm,p.target]
    by_cases h : s.val*(1-s.val)=0
    · exact (zero s h).trans (zero t (e₁.symm.trans h)).symm
    rw [show s=t from Subtype.ext (mul_right_cancel₀ h e₂)]
  have hs : Function.Surjective trace := Set.rangeFactorization_surjective
  obtain ⟨u,hu⟩ := hs.hasRightInverse
  have e (t) : p (u (trace t)) = p t := equal _ _ (hu _)
  have c : Continuous (p ∘ u) := by
    apply (trace.continuous.isClosedMap.isQuotientMap trace.continuous hs).continuous_iff.mpr
    exact p.continuous.congr fun t => (e t).symm
  exact ⟨⟨p ∘ u,c⟩,e⟩

def turn : Path (trace 0) (trace 0) := ⟨trace,rfl,trace_closed.symm⟩

theorem loops_of_guided (o : Y) (h : ∀ g : C(LoopSpace,Y), Guided o g) (x : Y) :
    Subsingleton (π_ 1 Y x) := by
  apply pi_one
  intro p
  obtain ⟨g,e⟩ := trace_lift p
  have gx : x = g (trace 0) := (e 0 |>.trans p.source).symm
  have hc : p = (turn.map g.continuous).cast gx gx := by
    apply Path.ext
    exact funext fun t => (e t).symm
  have hk : Path.refl x = (Path.refl (g (trace 0))).cast gx gx := by
    apply Path.ext
    exact funext fun _ => gx
  rw [hc,hk]
  exact (h g).loop turn

end FiniteOrderTools.FiniteGerms.RankOne
