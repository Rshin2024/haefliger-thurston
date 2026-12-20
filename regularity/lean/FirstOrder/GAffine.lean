import FirstOrder.Base
import FiniteDirect.FoldAffine

/-! Arbitrary affine parameter restrictions of joint order-one transport arrays. -/
noncomputable section
namespace HTFirst.Time
open FiniteTransport FiniteOrderTools Strip
open AffinePlot (Point bary interpolate bary_comp)

variable {n k m : ℕ} {I : Type}

private def rowRead (v : V m → Point k) (T : Row n k) : Row n m := by
  refine ⟨fun a b => T.val (bary v a) (bary v b),
    fun _ _ => T.property.identity _ _, fun _ _ _ _ => T.property.composition _ _ _ _, ?_, ?_⟩
  · obtain ⟨R,hR⟩ := T.property.support
    exact ⟨R,fun _ _ _ hx => hR _ _ _ hx⟩
  intro a b x
  obtain ⟨W,hW,G,hG,e⟩ := T.property.smooth (bary v a) (bary v b) x
  let F := fun p : Parameters m × Parameters m × E n =>
    (interpolate v p.1, interpolate v p.2.1, p.2.2)
  have hF : ContDiff ℝ FiniteDirect.order F :=
    ((interpolate v).contDiff.comp contDiff_fst).prodMk
      (((interpolate v).contDiff.comp contDiff_snd.fst).prodMk contDiff_snd.snd)
  refine ⟨F ⁻¹' W, hF.continuous.continuousAt.preimage_mem_nhds hW,
    G ∘ F, hG.comp hF.contDiffOn (fun _ hu => hu), ?_⟩
  exact fun s t y hy => e (bary v s) (bary v t) y hy

private def arrayRead (v : V m → Point k) (T : Arr n I k) : Arr n I m :=
  ⟨fun i => rowRead v (T.val i), fun ε h =>
    (T.property ε h).mono fun _ hi a b x => hi (bary v a) (bary v b) x⟩

/-- The same affine parameter map acts on both ends of every transport. -/
def affine (n : ℕ) (I : Type) : Strip.Affine (obj n I) where
  read := arrayRead
  vertex {m k} v T := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    funext a b
    change (T.val i).val (bary (AffinePlot.corner ∘ v) a) (bary (AffinePlot.corner ∘ v) b) =
      (T.val i).val (stdSimplex.map v a) (stdSimplex.map v b)
    rw [Box.bary_vertex,Box.bary_vertex]
  comp u v T := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    funext a b
    exact congrArg₂ (T.val i).val (bary_comp u v a) (bary_comp u v b)

theorem read_apply (v : V m → Point k) (T : Arr n I k) (s : I) (a b : Δ m) (x : E n) :
    (((affine n I).read v T : Arr n I m).val s).val a b x =
      (T.val s).val (bary v a) (bary v b) x := rfl

theorem read_bound (v : V m → Point k) (T : Arr n I k) (s : I)
    {ε : ℝ} (h : Bound (T.val s) ε) :
    Bound (((affine n I).read v T : Arr n I m).val s) ε :=
  fun a b x => h (bary v a) (bary v b) x

end HTFirst.Time
