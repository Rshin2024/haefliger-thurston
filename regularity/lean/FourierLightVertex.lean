import FourierLightPlacement
/-!
# Recovery of the actual thin vertex-reading chain at its prescribed slots
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real Smooth AffinePlot.Sheets Prefix Prefix.Graded Prefix.Torus
open scoped Classical Topology ContDiff
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {t : Bootstrap.Parameters} {Q : Round.Plan ι t}
    {i r n k K : ℕ} {g : Lifts ι} {ε d : ℝ}

namespace Light
open AffinePlot AffinePlot.Stairs
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {A W T : ℝ} {p m b N : ℕ}

open Tail.Bar
variable {G H : Type} [Group G] [Group H] {l : ℕ→ℕ}

namespace Samples
variable {P : Finset G} {u : ℕ→G→H}

variable {a : ℕ→G→Pieces ι}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : ℕ→G→Rapid.Diff E} {e : E ≃L[ℝ] Space ι}

open ThinArray
variable {D B : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {α β γ : Weight ℕ}


lemma Law.agree {u : ℕ→G→H} (v : Law u)
    {x y : Normal G} (p : proj G x=proj G y) :
    ∀ᶠ j in atTop, proj H (induced (u j) x)=proj H (induced (u j) y) := by
  filter_upwards [v.zero (x:=x-y) (by rw [map_sub,p,sub_self])] with j h
  rwa [map_sub,map_sub,sub_eq_zero] at h

def vertices {X : Type} [Group X] (v : Fin (n+1)→X) := Tuples.simplex (List.ofFn v)

def base (x : ThinArray.Chains α D B n) : Normal (tails α D B) :=
  ∑ u ∈ x.support, x u • vertices (ThinArray.vertices u)

lemma base_proj (x : ThinArray.Chains α D B n) : proj _ (base x) = ThinArray.read n x := by
  have h : x = ∑ u ∈ x.support, x u • ThinArray.generator u := by
    simp only [ThinArray.generator,Finsupp.smul_single,smul_eq_mul,mul_one]
    exact x.sum_single.symm
  conv_rhs => rw [h]
  rw [base,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [map_zsmul,map_zsmul,read_generator];rfl

def raw (x : ThinArray.Chains α D B n) (j : ℕ) : Normal (Rapid.Diff (D×B)) :=
  ∑ u ∈ x.support, x u • vertices (AffinePlot.Stairs.vertices (u.val j))

lemma vertex_reading (x : ThinArray.Chains α D B n) :
    ∀ᶠ j in atTop, induced (fun g => (rep g).val j) (base x) = raw x j := by
  have h (u : ThinArray.Simplex α D B n) (i : Fin (n+1)) : ∀ᶠ j in cofinite,
      (rep (ThinArray.vertices u i)).val j = (u.val j).val (AffinePlot.corner i) :=
    project_eq.mp (rep_eq _)
  rw [←Nat.cofinite_eq_atTop]
  filter_upwards [(eventually_all_finset x.support).mpr (fun u _ => eventually_all.mpr (h u))]
    with j e
  rw [base,map_sum,raw]
  apply Finset.sum_congr rfl
  intro u hu
  rw [map_zsmul,vertices,vertices,induced_simplex,List.map_ofFn]
  exact congrArg (fun f => x u • Tuples.simplex (List.ofFn f)) (funext (e u hu))

def chart (e : (D×B) ≃L[ℝ] Space ι) (α : Weight ℕ) (j : ℕ) :=
  (Rapid.linearChange e).toMonoidHom.comp (Rapid.linearChange
    (ThinArray.stretch D B (α.val j))).toMonoidHom

omit [DecidableEq ι] [Nonempty ι] in
lemma translated (e : (D×B) ≃L[ℝ] Space ι) (x : ThinArray.Chains α D B n) :
    ∀ᶠ j in atTop, induced (map e (expansion α) j) (base x) =
      induced (chart e α j) (raw x j) := by
  filter_upwards [vertex_reading x] with j h
  rw [←h,induced_comp];rfl

omit [DecidableEq ι] [Nonempty ι] in
theorem Placement.vertex {x : ThinArray.Chains γ D B n}
    (t : Placement.Linear.Initial.Stage α β γ)
    (a : Placement ι t.level (expansion γ) (ThinArray.read n x) n) :
    ∀ᶠ j in atTop, proj _ (induced (localGroup ι).subtype (a.rows j)) =
      Tail.Bar.push (chart a.e γ (j+a.r)) (proj _ (raw x (j+a.r))) := by
  have q := prescribed D B t
  have h := (q.law a.e).agree (a.classOf.trans (base_proj x).symm)
  filter_upwards [a.exact,(tendsto_add_atTop_nat a.r).eventually h,
    (tendsto_add_atTop_nat a.r).eventually (translated a.e x)] with j w e b
  rw [w,e,b,push_proj]

end Samples
end Light

end HaefligerThurston.Fourier.Tower
