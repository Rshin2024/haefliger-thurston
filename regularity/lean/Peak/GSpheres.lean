import Family.GCardinal
import Peak.GManyIterate

/-! # A Cantor-indexed collection of pairwise freely nonhomotopic sphere maps

Each chosen map has no extension over its closed ball. The indexing states
only an ordinary family, with no continuity condition on the index.
-/
noncomputable section
namespace Peak.G
namespace Sph
open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms
open FiniteTransport.Box FiniteDirect.Recovery Cardinal HTNegative.Reverse
open scoped Topology

private def viewOf {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) : C(A,B) := ⟨e,e.continuous⟩

abbrev Round (k : ℕ) := ↥(Metric.sphere (0 : Model (k+1)) 1)
abbrev ClosedBall (k : ℕ) := ↥(Metric.closedBall (0 : Model (k+1)) 1)

private def freeRel (k : ℕ) (Y : Type) [TopologicalSpace Y] : Setoid C(Round k,Y) :=
  ⟨ContinuousMap.Homotopic, ContinuousMap.Homotopic.equivalence⟩

private abbrev Classes (k : ℕ) (Y : Type) [TopologicalSpace Y] :=
  Quotient (freeRel k Y)

private def label {k : ℕ} {Y : Type} [TopologicalSpace Y] (f : C(Round k,Y)) :
    Classes k Y := Quotient.mk (freeRel k Y) f

private lemma label_eq {k : ℕ} {Y : Type} [TopologicalSpace Y] {f g : C(Round k,Y)} :
    label f = label g ↔ f.Homotopic g :=
  ⟨fun e => Quotient.exact e, fun e => Quotient.sound e⟩

private theorem loses_nothing [FiniteDirect.Regularity] {k : ℕ} {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y]
    (e : Y ≃ₜ W) (f g : C(Edge k,W)) :
    let view := fun f : C(Edge k,W) =>
      (viewOf e.symm).comp (f.comp (viewOf (sphereHomeo k).symm))
    label (view f) = label (view g) → f.Homotopic g := by
  intro view h
  have lift (p : C(Edge k,W)) :
      (viewOf e).comp ((view p).comp (viewOf (sphereHomeo k))) = p := by
    apply ContinuousMap.ext
    intro x
    change e (e.symm (p ((sphereHomeo k).symm (sphereHomeo k x)))) = p x
    rw [Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]
  have a := (ContinuousMap.Homotopic.refl (viewOf e)).comp
    ((label_eq.mp h).comp (ContinuousMap.Homotopic.refl (viewOf (sphereHomeo k))))
  rwa [lift f,lift g] at a

private theorem free_lower [FiniteDirect.Regularity] {n k : ℕ} {Y : Type}
    [TopologicalSpace Y] (y : Y) (e : Y ≃ₜ Framed n)
    (h : ManyCycles (obj (center n)) k)
    (lower : ∀ j ≤ k, FiniteDirect.Recovery.Fill n j) :
    2 ^ ℵ₀ ≤ #(Classes (k+1) Y) := by
  let _ : Nonempty (Classes (k+1) Y) := ⟨label (ContinuousMap.const _ y)⟩
  let φ := fun f : C(Edge (k+1),Framed n) =>
    label ((viewOf e.symm).comp (f.comp (viewOf (sphereHomeo (k+1)).symm)))
  obtain ⟨Φ,hΦ⟩ := FiniteDirect.Recovery.classify n (k+1)
  obtain ⟨c,_,hc⟩ := FiniteDirect.Recovery.Cone.operators (n:=n) (k:=k) lower
  let data (t : FiniteDirect.Recovery.Cell n (k+1)) :
      {u : Fin ((k+1)+2) → FiniteDirect.Recovery.Cell n (k+1) //
        FiniteDirect.Recovery.Matches u} :=
    ⟨FiniteDirect.Recovery.Cone.faces c t,(hc t).matches⟩
  exact cardinal_lift (X := obj (center n)) (m := k) (I := Classes (k+1) Y) (h := h)
    (F := fun t => φ (Φ (data t)))
    (L := fun t => shell (FiniteDirect.Recovery.Cone.faces c t))
    (hf := fun t u he => hΦ (data t) (data u)
      (loses_nothing e (Φ (data t)) (Φ (data u)) he))
    (hl := fun z hz => shell_sum (n := n) (k := k) c z hz)

private theorem avoid {A : Type} (h : 2 ^ ℵ₀ ≤ #A) (a : A) :
    ∃ f : (ℕ → Bool) → A, Function.Injective f ∧ ∀ z, f z ≠ a := by
  have h' : #(ℕ → Bool) ≤ #A := HTNegative.M.binary_card.trans_le h
  obtain ⟨e⟩ := h'
  let ins (b : Bool) (z : ℕ → Bool) : ℕ → Bool := fun n => Nat.casesOn n b z
  have diff (z) : e (ins false z) ≠ e (ins true z) := by
    intro he
    exact Bool.false_ne_true (congrFun (e.injective he) 0)
  have ex (z) : ∃ b, e (ins b z) ≠ a := by
    by_cases hv : e (ins false z) = a
    · exact ⟨true, fun he => diff z (hv.trans he.symm)⟩
    · exact ⟨false,hv⟩
  choose b hb using ex
  refine ⟨fun z => e (ins (b z) z), ?_, hb⟩
  intro z w he
  exact funext fun n => congrFun (e.injective he) (n+1)

open scoped unitInterval
private def shrinkSphere (k : ℕ) : C(I × Round k,ClosedBall k) := {
    toFun p := ⟨(1-p.1.val) • p.2.val,by
      rw [mem_closedBall_zero_iff,norm_smul,
        mem_sphere_zero_iff_norm.mp p.2.property,
        Real.norm_of_nonneg (sub_nonneg.mpr p.1.property.2),mul_one]
      exact sub_le_self _ p.1.property.1⟩
    continuous_toFun := by fun_prop }

private theorem extension_class {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y]
    {k : ℕ} (y : Y) (f : C(Round k,Y)) (g : C(ClosedBall k,Y))
    (h : ∀ z : Round k, g ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ = f z) :
    label f = label (ContinuousMap.const (Round k) y) := by
  let c : ClosedBall k := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let p := PathConnectedSpace.somePath (g c) y
  have hg : f.Homotopic (ContinuousMap.const _ (g c)) := by
    refine ⟨⟨g.comp (shrinkSphere k), ?_, ?_⟩⟩
    · intro z
      refine Eq.trans (congrArg g ?_) (h z)
      apply Subtype.ext
      change (1 - (0 : ℝ)) • z.val = z.val
      rw [sub_zero, one_smul]
    · intro z
      refine congrArg g (show shrinkSphere k (1,z) = c from ?_)
      apply Subtype.ext
      change (1 - (1 : ℝ)) • z.val = 0
      rw [sub_self,zero_smul]
  have hp : (ContinuousMap.const (Round k) (g c)).Homotopic (ContinuousMap.const _ y) :=
    ⟨⟨⟨fun x => p x.1, p.continuous.comp continuous_fst⟩, fun _ => p.source,
      fun _ => p.target⟩⟩
  exact label_eq.mpr (hg.trans hp)


private theorem shell_fill {d : Shape} (low : (d.p-1)*d.d < d.n) :
    ∀ k ≤ d.n+d.p-1, @FiniteDirect.Recovery.Fill (reg d) d.n k := by
  let _ := reg d
  let y := PlainFiniteHaefliger.basepoint d.n
  intro k hk
  have hp := d.hp
  have bound : k ≤ d.n + (d.p-1) := by omega
  exact boundary_fill (relative _ _) (null_of_plain_pi d.hn y
    (HTRange.through d.n (d.d+1) (d.p-1) (Nat.succ_le_succ d.hd) low y k bound))

end Sph

open Sph HTNegative.Reverse FiniteOrderTools

/-- At the first degree beyond the strict range the sphere maps can
be indexed by all binary sequences, with pairwise distinct free homotopy
classes and no extensions across their balls. -/
theorem many_spheres {d : Shape} (low : (d.p-1)*d.d < d.n)
    (h : HTNegative.Reverse.ManyCycles (joint d) (d.p-1)) :
    ∃ F : (ℕ → Bool) → C(Sph.Round (d.n+d.p), Space d),
      (∀ b c, b ≠ c → ¬(F b).Homotopic (F c)) ∧
      ∀ b, ¬ ∃ g : C(Sph.ClosedBall (d.n+d.p), Space d),
        ∀ z : Sph.Round (d.n+d.p), g ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ = F b z := by
  let _ := reg d
  let p := PlainFiniteHaefliger.basepoint d.n
  let _ := Extension.path_of_zero
    (HTRange.through d.n (d.d+1) (d.p-1) (Nat.succ_le_succ d.hd) low p 0 (Nat.zero_le _))
  have high := free_lower (n := d.n) (k := d.n+d.p-1) p
    (PlainFiniteHaefliger.fiberHomeo d.n)
    (HTFamily.G.many_center (many_free low h)) (shell_fill low)
  have hp := d.hp
  rw [show d.n+d.p-1+1 = d.n+d.p by omega] at high
  obtain ⟨e,he,h₀⟩ := avoid high (label (ContinuousMap.const _ p))
  have choose_rep (z : ℕ → Bool) : ∃ f, label f = e z :=
    Quotient.exists_rep (e z)
  choose F hF using choose_rep
  refine ⟨F, ?_, ?_⟩
  · intro b c neq heq
    exact neq (he ((hF b).symm.trans ((label_eq.mpr heq).trans (hF c))))
  · rintro b ⟨g,hg⟩
    exact h₀ b ((hF b).symm.trans (extension_class p (F b) g hg))

end Peak.G
