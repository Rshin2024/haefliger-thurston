import PlaceRelabelReader

/-!
# Exact agreement for relabelings at the same geometric positions

The image windows and cutoff choices of two plans may differ. Only
the outer row, the scales and the actual address need to agree.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear.Relabel
open Rapid ThinArray AffinePlot Set Filter Real Refinement

variable {I J S D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {a : Weight I} {b : Weight J} {B : Plan I S} {C : Plan J S}
  {c : Weight S} {w : Witness c} {n p : ℕ} {f : Relabel a b}

structure SamePlace (f : Relabel a b) (B : Plan I S) (C : Plan J S) : Prop where
  owner : ∀ i, C.owner (f.slot i) = B.owner i
  first : C.L = B.L
  second : C.D = B.D
  location : ∀ i, C.q (f.slot i) = B.q i

namespace SamePlace

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma point (h : SamePlace f B C) (i : I) (z : Placement.Space D P) :
    C.point (f.slot i) z = B.point i z := by
  rw [Plan.point,h.first,h.second,h.location,h.owner]
  rfl

lemma graph (h : SamePlace f B C) {x : I → Diff (Placement.Space D P)}
    {y : J → Diff (Placement.Space D P)} {z : S → Diff (Placement.Space D P)}
    (hg : C.Graph y z) (hx : ∀ i, y (f.slot i) = x i)
    (hy : ∀ j ∉ range f.slot, y j = 1) : B.Graph x z := by
  intro o u v huv
  rw [hg o u v huv]
  constructor
  · rintro ⟨j,hj,q,hu,hv⟩
    by_cases e : j ∈ range f.slot
    · obtain ⟨i,rfl⟩ := e
      rw [h.point] at hu
      rw [h.point,hx] at hv
      exact ⟨i,(h.owner i).symm.trans hj,q,hu,hv⟩
    rw [hy j e] at hv
    exact (huv (hu.symm.trans hv)).elim
  rintro ⟨i,hi,q,hu,hv⟩
  exact ⟨f.slot i,(h.owner i).trans hi,q,(h.point i q).trans hu,
    by rw [h.point,hx];exact hv⟩

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]

lemma output (h : SamePlace f B C) (hB : B.Suitable a) (hC : C.Suitable b) (o : S)
    {K L : ℝ} (hk : 1 ≤ K) (hl : 1 ≤ L) (σ : Resident B a D P K n)
    (τ : Resident C b D P L n) (e : f.simplex σ.family = τ.family) :
    σ.output hB hk o = τ.output hC hl o := by
  apply Plot.ext
  intro t
  have hx (i : I) : (τ.sample hC t).val (f.slot i) = (σ.sample hB t).val i := by
    change (τ.family.val _).val t = (σ.family.val _).val t
    rw [← e,f.simplex_hit]
  have hy (j : J) (hj : j ∉ range f.slot) : (τ.sample hC t).val j = 1 := by
    change (τ.family.val _).val t = _
    rw [← e,f.simplex_miss _ hj,constant_value]
  exact congrFun ((Plan.gather_graph hk (σ.sample hB t)).unique
    (h.graph (Plan.gather_graph hl (τ.sample hC t)) hx hy)) o

theorem ordinary (h : SamePlace f B C) (hB : B.Suitable a) (hC : C.Suitable b) (o : S)
    (low : Lower a ℝ (D × P) (p+1)) (high : Lower b ℝ (D × P) (p+1))
    (x : (slots a ℝ (D × P)).Q.H (p+1)) :
    (ordinaryPacking hC o high).value ((f.projected ℝ (D × P)).map (p+1) x) =
      (ordinaryPacking hB o low).value x :=
  f.compatible_placed (g:=ordinaryReader hB o) (h:=ordinaryReader hC o)
    (fun hk hl σ τ e => h.output hB hC o hk hl σ τ e) hB hC low high x

theorem simultaneous (h : SamePlace f B C) (hB : B.Suitable a) (hC : C.Suitable b)
    (e : w.val = B.L) (d : w.val = C.L)
    (low : Lower a ℝ (D × P) (p+1)) (high : Lower b ℝ (D × P) (p+1))
    (x : (slots a ℝ (D × P)).Q.H (p+1)) :
    (simultaneousPacking hC d high).value ((f.projected ℝ (D × P)).map (p+1) x) =
      (simultaneousPacking hB e low).value x := by
  apply f.compatible_placed (g:=simultaneousReader hB e) (h:=simultaneousReader hC d)
    _ hB hC low high x
  intro K L n hk hl σ τ he
  apply Simplex.ext
  intro i
  apply Plot.ext
  intro t
  exact congrArg (fun z => linearChange (regroup D P) (Plot.val z t))
    (h.output hB hC i hk hl σ τ he)

end SamePlace
end HaefligerThurston.Placement.Linear.Relabel
