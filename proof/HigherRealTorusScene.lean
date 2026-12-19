import HigherRealTorusRatios

/-! Arbitrary admissible singleton and paired tuples as test scenes.
A proof valid eventually on scenes yields one simultaneous threshold
for every actual input tuple at the given scale. -/

noncomputable section
namespace HaefligerThurston.TorusCalc
open Filter Scene Fourier Fourier.Tower AffinePlot.Sheets Prefix.Phase

variable {ι : Type} [Fintype ι] {j d n : ℕ}

def entry (ι : Type) [Fintype ι] (d : ℕ) (e : Env) :=
  Pass.cloud ι e.k (e.σ^(2*(d+1))) e.r₀ e.M

def tight (ι : Type) [Fintype ι] (d : ℕ) (e : Env) :=
  Pass.precise (entry ι d e) e.k (e.σ^e.Q)

structure Sample (ι : Type) [Fintype ι] (d j : ℕ) where
  e : Env
  a : Fin j → Actual ι
  b : Fin j → Actual ι
  test : ∀ i, (a i,b i) ∈ tight ι d e

instance : Scene (Sample ι d j) := ⟨Sample.e⟩

namespace Sample

lemma self {a : Actual ι} {e : Env} (h : a ∈ entry ι d e) : (a,a) ∈ tight ι d e := by
  refine ⟨h,h,?_⟩
  rw [sub_self]
  intro x k _
  rw [show (0 : Smooth.Space ι → Smooth.Space ι) = fun _ => 0 from rfl,
    iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]
  exact pow_nonneg e.pos.le _

lemma single {f : Env → (Fin j → Actual ι) → Prop}
    (h : ∀ᶠ x : Sample ι d j in stage, f x.e x.a) :
    ∀ᶠ e in request, ∀ a, (∀ i, a i ∈ entry ι d e) → f e a := by
  have u := eventually_comap.mp h
  filter_upwards [u] with e he
  exact fun a ha => he ⟨e,a,a,fun i => self (ha i)⟩ rfl

lemma pair {f : Env → (Fin j → Actual ι) → (Fin j → Actual ι) → Prop}
    (h : ∀ᶠ x : Sample ι d j in stage, f x.e x.a x.b) :
    ∀ᶠ e in request, ∀ a b, (∀ i, (a i,b i) ∈ tight ι d e) → f e a b := by
  have u := eventually_comap.mp h
  filter_upwards [u] with e he
  exact fun a b hab => he ⟨e,a,b,hab⟩ rfl

lemma covers (f : Sample ι d j → Fin j → Actual ι)
    (h : ∀ x i, f x i ∈ entry ι d x.e) : Covered d f := by
  intro i
  refine ⟨Eventually.of_forall (fun x => (h x i).1),?_,?_⟩
  · intro r
    refine ⟨1,zero_le_one,?_⟩
    filter_upwards [meet (Ω:=Sample ι d j) {k:=r}] with x e
    rw [mul_one]
    exact (Fourier.Tame.gauge_mono _ e.k).trans (h x i).2.1
  · exact Expense.free (Eventually.of_forall fun x => (h x i).2.2)

lemma left : Covered d (a (ι:=ι) (j:=j) (d:=d)) := covers _ (fun x i => (x.test i).1)

lemma right : Covered d (b (ι:=ι) (j:=j) (d:=d)) := covers _ (fun x i => (x.test i).2.1)

lemma precise (n : ℕ) : Fine d n (a (ι:=ι) (j:=j) (d:=d)) b := by
  intro r
  filter_upwards [meet (Ω:=Sample ι d j) {k:=r,Q:=2*(d+n)}] with x hx
  intro i
  let g := Mix.pick (x.a i)
  let h := Mix.pick (x.b i)
  have hg : Rapid.Size (displacement h - displacement g) r (σ x ^ (2*(d+n))) := by
    have he := ((x.test i).2.2).mono hx.k
      (pow_le_pow_of_le_one (positive x).le (unit x) hx.Q)
    rw [displacement,displacement,sub_sub_sub_cancel_right,← neg_sub]
    intro y l hl
    rw [iteratedFDeriv_neg_apply,norm_neg]
    exact he y l hl
  have hu := size_smul (V:=displacement h - displacement g) ((regular h).smooth.sub (regular g).smooth) hg ((clock x).val^d)⁻¹
  rw [smul_sub] at hu
  have ht := positive x
  apply hu.mono le_rfl
  change |((σ x^2)^d)⁻¹| * σ x ^ (2*(d+n)) ≤ (σ x^2)^n
  rw [abs_of_pos (by positivity),pow_mul,pow_add,inv_mul_cancel_left₀ (by positivity)]

end Sample
end HaefligerThurston.TorusCalc
