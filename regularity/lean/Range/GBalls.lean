import Range.GBallsCover
import Range.GNear
import Range.LInverseOn

/-! # Finite coordinate-ball neighborhoods of the image of a covered compact set -/
noncomputable section
namespace HTRange.Geo
open FiniteTransport Critical.Component Metric

variable {n r : ℕ} {K U : Set (E n)}

private lemma image_ball_like (f : E n → E n) (hf : ContDiff ℝ r f) (hr : 1 ≤ r)
    {c : E n} {R : ℝ} (hR : 0 < R) (hi : Set.InjOn f (ball c R))
    (hu : ∀ x ∈ ball c R, IsUnit (fderiv ℝ f x)) :
    BallLike r (f '' ball c R) := by
  obtain ⟨ho,g,hg,hgf⟩ := inverse_on f hf hr isOpen_ball hi hu
  refine ⟨ho,c,R,f,g,hR,?_,?_,fun x hx => hgf x hx,?_,hf.contDiffOn,hg⟩
  · exact fun x hx => ⟨x,hx,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    rwa [hgf x hx]
  · rintro _ ⟨x,hx,rfl⟩
    rw [hgf x hx]

/-- The closed image balls fit inside the prescribed target neighborhood. -/
theorem ball_region_closed (hK : IsCompact K) (cov : Cover K) (f : E n → E n)
    (hf : ContDiff ℝ r f) (hr : 1 ≤ r) (ho : IsOpen U) (h : Set.MapsTo f K U)
    (hi : Set.InjOn f K) (hu : ∀ x ∈ K, IsUnit (fderiv ℝ f x)) :
    ∃ V, BallUnion r V ∧ Set.MapsTo f K V ∧ closure V ⊆ U := by
  let F : ChartOn r Unit K := ⟨fun _ => f, Jets.const hf, fun _ => hi, fun _ => hu⟩
  obtain ⟨O,hO,hKO,hinj,hreg⟩ := F.near hr hK
  have hsub : K ⊆ O ∩ f ⁻¹' U := fun _ hx => ⟨hKO hx, h hx⟩
  obtain ⟨δ,hδ,hfit⟩ := hK.exists_thickening_subset_open
    (hO.inter (ho.preimage hf.continuous)) hsub
  obtain ⟨m,c,R,hR,disj,cover,star⟩ := cov δ hδ
  have inside (i : Fin m) : closedBall (c i) (R i) ⊆ O ∩ f ⁻¹' U := by
    intro x hx
    obtain ⟨_,_,hit⟩ := star i
    obtain ⟨b,hb,hd,_⟩ := hit x hx
    exact hfit (mem_thickening_iff.mpr ⟨b,hb,hd⟩)
  have domain (i : Fin m) : ball (c i) (R i) ⊆ O :=
    fun _ hx => (inside i (ball_subset_closedBall hx)).1
  let V (i : Fin m) := f '' ball (c i) (R i)
  let W (i : Fin m) := f '' closedBall (c i) (R i)
  have incl (i : Fin m) : V i ⊆ W i := Set.image_mono ball_subset_closedBall
  have pair : Pairwise fun i j => Disjoint (W i) (W j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have e : y = x := hinj () (inside j hy).1 (inside i hx).1 he
    subst y
    exact Set.disjoint_left.mp (disj hij) hx hy
  refine ⟨⋃ i, V i, ⟨Fin m, inferInstance, V, ?_, ?_, rfl⟩, ?_, ?_⟩
  · intro i
    exact image_ball_like f hf hr (hR i) ((hinj ()).mono (domain i))
      (fun x hx => hreg () x (domain i hx))
  · exact fun i j hij => (pair hij).mono (incl i) (incl j)
  · intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (cover hx)
    exact Set.mem_iUnion.mpr ⟨i,x,hi,rfl⟩
  · have closed : IsClosed (⋃ i, W i) :=
      isClosed_iUnion_of_finite fun i =>
        ((isCompact_closedBall (c i) (R i)).image hf.continuous).isClosed
    apply (closure_minimal (Set.iUnion_mono incl) closed).trans
    apply Set.iUnion_subset
    rintro i _ ⟨x,hx,rfl⟩
    exact (inside i hx).2

theorem ball_region (hK : IsCompact K) (cov : Cover K) (f : E n → E n)
    (hf : ContDiff ℝ r f) (hr : 1 ≤ r) (ho : IsOpen U) (h : Set.MapsTo f K U)
    (hi : Set.InjOn f K) (hu : ∀ x ∈ K, IsUnit (fderiv ℝ f x)) :
    ∃ V, BallUnion r V ∧ Set.MapsTo f K V ∧ V ⊆ U := by
  obtain ⟨V,hV,hfV,hVU⟩ := ball_region_closed hK cov f hf hr ho h hi hu
  exact ⟨V,hV,hfV,subset_closure.trans hVU⟩

end HTRange.Geo
