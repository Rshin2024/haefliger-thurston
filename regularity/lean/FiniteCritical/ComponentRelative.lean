import FiniteCritical.ComponentStraight

/-!
# A small displacement neighborhood is contractible on each path fiber

Straight interpolation gives a homotopy through genuine C^r permutations,
with the same support and both endpoints unchanged.
-/

noncomputable section
namespace Critical.Component

open Equiv Metric
open scoped unitInterval ContDiff
open FiniteOrderTools.Rapid

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {a R : ℝ}

theorem blend_size {u v : E → E} (hu : ContDiff ℝ r u) (hv : ContDiff ℝ r v)
    (hb : Size u r a) (hc : Size v r a) (t : I) :
    Size ((1-(t:ℝ)) • u + (t:ℝ) • v) r a := by
  intro x i hi
  have h₁ : ContDiff ℝ i ((1-(t:ℝ)) • u) := (Calculus.lower hu hi).const_smul (1-(t:ℝ))
  have h₂ : ContDiff ℝ i ((t:ℝ) • v) := (Calculus.lower hv hi).const_smul (t:ℝ)
  rw [iteratedFDeriv_add h₁ h₂,Pi.add_apply]
  exact (norm_add_le _ _).trans ((add_le_add
    (scaled_size hu hb _ (sub_nonneg.mpr t.property.2) x i hi)
    (scaled_size hv hc _ t.property.1 x i hi)).trans_eq (by ring))

variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem relative_small (hr : 1 ≤ r) (ha : a < 1) {p q : Paths E r}
    (hp : ∀ t, Small r R a (p.val t)) (hq : ∀ t, Small r R a (q.val t))
    (he : p.val 1 = q.val 1) : Relative p q := by
  let u := fun x : I × I =>
    (1-(x.1:ℝ)) • Pack.disp (q.val x.2) + (x.1:ℝ) • Pack.disp (p.val x.2)
  have ht : Continuous (fun x : I × I => (x.1:ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hu : Jets r u := (((family q).displacement.precomp continuous_snd).smul
    (continuous_const.sub ht)).add (((family p).displacement.precomp continuous_snd).smul ht)
  have hb (x : I × I) : Size (u x) r a := blend_size
    ((hq x.2).regular.sub contDiff_id) ((hp x.2).regular.sub contDiff_id)
    (hq x.2).size (hp x.2).size x.1
  have hs (x : I × I) (y : E) (hy : y ∉ closedBall (0:E) R) : u x y = 0 := by
    change (1-(x.1:ℝ)) • (q.val x.2 y - y) + (x.1:ℝ) • (p.val x.2 y - y) = 0
    rw [(hq x.2).supp _ hy,(hp x.2).supp _ hy,sub_self,smul_zero,smul_zero,add_zero]
  obtain ⟨H,hH,_,e⟩ := realize hr ha hu hs hb
  refine ⟨H,hH,?_,?_,?_,?_⟩
  · intro t
    apply disp_inj
    rw [e]
    change (1-(0:ℝ)) • Pack.disp (q.val t) + (0:ℝ) • Pack.disp (p.val t) = _
    simp
  · intro t
    apply disp_inj
    rw [e]
    change (1-(1:ℝ)) • Pack.disp (q.val t) + (1:ℝ) • Pack.disp (p.val t) = _
    simp
  · intro s
    apply disp_inj
    rw [e]
    simp only [u,start,← add_smul,sub_add_cancel,one_smul]
  · intro s
    apply disp_inj
    rw [e]
    simp only [u,he,← add_smul,sub_add_cancel,one_smul]

end Critical.Component
