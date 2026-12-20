import Range.CData
import FiniteCritical.ComponentRelative

/-! A small based plot and its affine vertex interpolant are joined by
a family of permutations with continuous spatial jets and common support. -/

noncomputable section
namespace HTRange.C
open FiniteTransport Critical.Component Critical.Shift Equiv Metric
open scoped unitInterval ContDiff
open FiniteOrderTools.Rapid

variable {n r k : ℕ} {x : XObj n r Set.univ k}

private theorem sum_jets {ι T : Type} [TopologicalSpace T]
    (s : Finset ι) (f : ι → T → E n → E n) (h : ∀ i, Jets r (f i)) :
    Jets r (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Jets.const (u := (0 : E n → E n)) contDiff_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

private def vertexDisp (x : XObj n r Set.univ k) (u : Δ k) : E n → E n :=
  ∑ i : Fin (k+1), u.val i • Critical.Pack.disp (x.val.val (stdSimplex.vertex i))

private theorem vertex_jets (x : XObj n r Set.univ k) : Jets r (vertexDisp x) := by
  unfold vertexDisp
  apply sum_jets Finset.univ (fun i (u : Δ k) =>
    u.val i • Critical.Pack.disp (x.val.val (stdSimplex.vertex i)))
  intro i
  have h := x.val.regular.displacement.regular (stdSimplex.vertex i)
  have hu : Continuous (fun u : Δ k => u.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  exact (Jets.const h).smul hu

private theorem vertex_size {R : ℝ}
    (h : ∀ u, Critical.Small r R (1/4) (x.val.val u)) (u : Δ k) :
    Size (vertexDisp x u) r (1/4) := by
  intro y j hj
  have hD (i : Fin (k+1)) :
      ContDiff ℝ r (Critical.Pack.disp (x.val.val (stdSimplex.vertex i))) :=
    (h _).regular.sub contDiff_id
  unfold vertexDisp
  rw [iteratedFDeriv_sum_apply (u := Finset.univ) (x := y)
    (f := fun i : Fin (k+1) => u.val i • Critical.Pack.disp (x.val.val (stdSimplex.vertex i)))
    (fun i _ =>
    ((Critical.Calculus.lower (hD i) hj).const_smul (u.val i)).contDiffAt)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, u.val i * (1/4 : ℝ) := Finset.sum_le_sum (fun i _ =>
      scaled_size (hD i) (h _).size _ (u.property.1 i) y j hj)
    _ = 1/4 := by rw [← Finset.sum_mul, u.property.2, one_mul]

private def movieDisp (x : XObj n r Set.univ k) (p : Δ k × I) : E n → E n :=
  (1-(p.2:ℝ)) • Critical.Pack.disp (x.val.val p.1) + (p.2:ℝ) • vertexDisp x p.1

private theorem movieDisp_apply (x : XObj n r Set.univ k) (u : Δ k) (t : I) (y : E n) :
    y + movieDisp x (u,t) y =
      (1-(t:ℝ)) • x.val.val u y +
      (t:ℝ) • ∑ i : Fin (k+1), u.val i • x.val.val (stdSimplex.vertex i) y := by
  simp only [movieDisp, vertexDisp, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
    Critical.Pack.disp, Pi.sub_apply, id_eq, smul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_smul, u.property.2, one_smul, sub_smul]
  abel

private theorem movieDisp_fixed {K : Set (E n)}
    (hs : ∀ u, Supported K (x.val.val u)) (p : Δ k × I)
    (y : E n) (hy : y ∉ K) : movieDisp x p y = 0 := by
  simp only [movieDisp, vertexDisp, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
    Critical.Pack.disp, Pi.sub_apply, id_eq, hs _ y hy, sub_self, smul_zero,
    Finset.sum_const_zero, add_zero]

private theorem convex_exists (hr : 2 ≤ r) (hx : Tiny x) :
    ∃ p : Δ k × I → Perm (E n), Family r p ∧
      ∀ z, Critical.Pack.disp (p z) = movieDisp x z := by
  rcases subsingleton_or_nontrivial (E n) with h | h
  · exact ⟨fun _ => 1, Family.one r, fun _ => funext fun _ => Subsingleton.elim _ _⟩
  obtain ⟨R,hR⟩ := hx
  have hs (u : Δ k) : Critical.Small r R (1/4) (x.val.val u) := by
    simpa only [x.val.start, inv_one, mul_one] using hR (origin k) u
  have ht : Continuous (fun p : Δ k × I => (p.2:ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hj : Jets r (movieDisp x) :=
    ((x.val.regular.displacement.precomp continuous_fst).smul (continuous_const.sub ht)).add
      (((vertex_jets x).precomp continuous_fst).smul ht)
  have hb (p : Δ k × I) : Size (movieDisp x p) r (1/4) :=
    blend_size ((hs p.1).regular.sub contDiff_id) ((vertex_jets x).regular p.1)
      (hs p.1).size (vertex_size hs p.1) p.2
  obtain ⟨p,hp,_,he⟩ := realize (by omega : 1 ≤ r) (by norm_num : (1/4 : ℝ) < 1)
    hj (movieDisp_fixed (fun u => (hs u).supp)) hb
  exact ⟨p,hp,he⟩

/-- The raw movie, prior to any change of base vertex. -/
def convex (hr : 2 ≤ r) (hx : Tiny x) : Δ k × I → Perm (E n) :=
  (convex_exists hr hx).choose

theorem convex_family (hr : 2 ≤ r) (hx : Tiny x) : Family r (convex hr hx) :=
  (convex_exists hr hx).choose_spec.1

theorem convex_apply (hr : 2 ≤ r) (hx : Tiny x) (u : Δ k) (t : I) (y : E n) :
    convex hr hx (u,t) y = (1-(t:ℝ)) • x.val.val u y +
      (t:ℝ) • ∑ i : Fin (k+1), u.val i • x.val.val (stdSimplex.vertex i) y := by
  rw [Critical.Pack.perm_eq_add_disp, convex, (convex_exists hr hx).choose_spec.2]
  exact movieDisp_apply x u t y

theorem convex_supported (hr : 2 ≤ r) (hx : Tiny x) {K : Set (E n)}
    (hs : ∀ u, Supported K (x.val.val u)) (p : Δ k × I) :
    Supported K (convex hr hx p) := by
  intro y hy
  rw [Critical.Pack.perm_eq_add_disp, convex, (convex_exists hr hx).choose_spec.2,
    movieDisp_fixed hs p y hy, add_zero]

theorem convex_zero (hr : 2 ≤ r) (hx : Tiny x) (u : Δ k) :
    convex hr hx (u,0) = x.val.val u := by
  apply Perm.ext
  intro y
  simp [convex_apply]

theorem convex_one_apply (hr : 2 ≤ r) (hx : Tiny x) (u : Δ k) (y : E n) :
    convex hr hx (u,1) y = ∑ i : Fin (k+1), u.val i • x.val.val (stdSimplex.vertex i) y := by
  simp [convex_apply]

theorem convex_congr_apply (hr : 2 ≤ r) (hx : Tiny x)
    {x' : XObj n r Set.univ k} (hx' : Tiny x') {y y' : E n}
    (he : ∀ s, x.val.val s y = x'.val.val s y') (p : Δ k × I) :
    convex hr hx p y = convex hr hx' p y' := by
  obtain ⟨u,t⟩ := p
  simp only [convex_apply, he]

end HTRange.C

