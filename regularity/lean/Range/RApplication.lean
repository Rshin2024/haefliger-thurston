import Range.RBundle
import Range.RMove
import Range.BInclLemmas

/-! The moving chart operators on a single native word. -/
noncomputable section
namespace HTRange.R
open FiniteTransport FiniteOrderTools.Placement.Linear

variable {p n r B k m : ℕ} {ρ : ℝ}
  {D : Geo.ArrowData p n r B} {W : Shape p B → Set (Set (E n))}
  {A : AtomSystem D.K W (fun {_ _} a => (D.chart a).f ())}
  (L : Geo.Local D A ρ) (M : Marks) (hr : 1 ≤ r) (hB : 0 < B) (low : Lower n r p)

lemma into (c : SmallCell p B ρ k) (t : Δ k) :
    Set.MapsTo ((L.F c).f t) (D.K c.first) (L.V c) := by
  intro x hx
  obtain ⟨i,hi⟩ := (A.P c.first).cover x hx
  exact ((L.P c).split i).sub (L.into c i t hi)

lemma on_mask (c : SmallCell p B ρ k) (u : Set (A.ι c.first))
    (t : Δ k) (x : E n) (hx : x ∈ D.K c.first) :
    (L.F c).f t x ∈ (L.P c).region u ↔ x ∈ (A.P c.first).region u := by
  obtain ⟨i,hi⟩ := (A.P c.first).cover x hx
  rw [(L.P c).mem_region_iff (L.into c i t hi), (A.P c.first).mem_region_iff hi]

abbrev reading (c : SmallCell p B ρ k) :
    Shuffler (Z n r M (D.K c.first)) (Z n r M (L.V c)) k :=
  moveShuffle M hr (D.compact c.first) (L.openV c) (L.F c) (into L c)

lemma reading_mask (c : SmallCell p B ρ k) (u : Set (A.ι c.first))
    (x : (Z n r M (D.K c.first)).A) :
    ((L.P c).keep r M u).linear ((reading L M hr c).eval x) =
      (reading L M hr c).eval (((A.P c.first).keep r M u).linear x) :=
  moveShuffle_keep M hr (D.compact c.first) (L.openV c) (L.F c) (into L c)
    ((A.P c.first).region_split u) ((L.P c).region_split u) (on_mask L c u) x

lemma reading_face (c : SmallCell p B ρ k)
    (e : Fin (m+1) ↪o Fin (k+1)) (x : (Z n r M (D.K c.first)).A) :
    ((reading L M hr c).restrict e).eval x =
      (revG L M c e).linear ((reading L M hr (c.sub e)).eval
        ((zChart hr M (D.chart (c.arrow e)) (D.maps (c.arrow e))).linear x)) :=
  moveShuffle_face M hr (D.compact c.first) (L.openV c) (L.F c) (into L c)
    (D.compact (c.sub e).first) (L.openV (c.sub e)) (L.F (c.sub e)) (into L (c.sub e))
    e (D.chart (c.arrow e)) (D.maps (c.arrow e))
    ((L.P (c.sub e)).region_split ((A.refines (c.arrow e)).imageMask Set.univ))
    (revG_sub L c e) (revG_track L c e) (L.face c e) x

def localEval : ∀ k, (atlas hr hB D A M low L).carrier.Ops k :=
  fun _ c => (reading L M hr c).eval

theorem evaluation :
    (atlas hr hB D A M low L).carrier.Eval (localEval L M hr hB low) where
  grade := by
    intro k m c x hx
    exact (reading L M hr c).grade hx
  mask := by
    intro k m c u x _
    exact reading_mask L M hr c u x
  eq := by
    intro k m c x _
    cases k with
    | zero =>
      rw [Carrier.bound_zero,Pi.zero_apply,AddMonoidHom.zero_apply,pow_zero,one_smul,zero_add]
      exact (reading L M hr c).d_zero x
    | succ k =>
      refine ((reading L M hr c).d_succ x).trans ?_
      rw [Carrier.bound_succ, Carrier.delta_apply]
      apply congrArg (· + _)
      refine Finset.sum_congr rfl fun i _ => ?_
      exact congrArg (fun u => (-1:ℤ)^i.val • u) (reading_face L M hr c i.succAboveOrderEmb x)

lemma reading_univ (c : SmallCell p B ρ 0) (hc : c.val.h = 0)
    {x : (Z n r M (D.K c.first)).A} (hx : x ∈ (Z n r M (D.K c.first)).grade m) :
    (zIncl n r M (Set.subset_univ (L.V c))).linear ((reading L M hr c).eval x) =
      (zIncl n r M (Set.subset_univ (D.K c.first))).linear x := by
  have sub : D.K c.first ⊆ L.V c := by
    intro y hy
    exact (L.vertex c hc (Critical.Component.origin 0) y hy) ▸ into L c (Critical.Component.origin 0) hy
  unfold reading
  rw [moveShuffle_vertex M hr (D.compact c.first) (L.openV c) (L.F c) (into L c) sub
    (L.vertex c hc) hx, ← Model.Map.comp_linear, zIncl_comp]

end HTRange.R
