import PrefixJetCorrection
/-!
# Bounds over every central truncation at one final precision

The outlier exponent remains N-a when the active quotient only contains
grades below c≤N. Zero extension to the nominal group, multiplication
there, and the surjective truncation homomorphism prove this exactly.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Graded.Stage
open Smooth Polynomial Finset Torus
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n N m : ℕ}
  {t h R S : ℝ}

omit [DecidableEq ι] in
lemma Bound.enlarge {x : Stage ι H n} (ht : 0 ≤ t) (e : R ≤ S)
    (u : Bound N t h R x) : Bound N t h S x :=
  fun i a ha => Witness.Cut.enlarge ht e (u i a ha)

lemma Bound.one (H : Radius) (ι : Type) [Fintype ι] [DecidableEq ι]
    (n N : ℕ) (ht : 0≤t) (h : ℝ) (hr : 0≤R) : Bound N t h R (1:Stage ι H n) := by
  intro i a _
  refine ⟨fun k => ?_,fun k _ => ?_,fun k _ => ?_⟩ <;>
    simp only [table,one_jet,Pi.zero_apply,modes_zero,norm_zero]
  · exact hr
  · positivity

omit [DecidableEq ι] in
lemma Bound.full {x : Stage ι H m} (u : Bound N t h R x) (ht : 0≤t) (hr : 0≤R) :
    Effective t H.val h R N x.jet := by
  refine ⟨fun a _ => x.valid.regular a,fun i a _ => ?_⟩
  by_cases ha : a ∈ Ico 1 (m+2)
  · exact u i a ha
  refine ⟨fun k => ?_,fun k _ => ?_,fun k _ => ?_⟩ <;>
    simp only [table,x.valid.outside a ha,modes_zero,norm_zero]
  · exact hr
  · positivity

omit [DecidableEq ι] in
lemma Bound.active {x : Stage ι H m} (u : Bound N t h R x) (ht : 0≤t) (hr : 0≤R) :
    Effective t H.val H.val R (m+2) x.jet := by
  refine ⟨fun a _ => x.valid.regular a,fun i a ha =>
    ⟨(u i a ha).1,fun k hk => ?_,(u i a ha).2.2⟩⟩
  rw [(u i a ha).2.2 k hk,norm_zero];positivity

omit [DecidableEq ι] in
lemma Bound.pad {x : Stage ι H m} (u : Bound (n+2) t h R x) (ht : 0≤t) (hr : 0≤R) (e : m ≤ n) :
    Bound (n+2) t h R (Stage.pad e x) := (u.full ht hr).fits

lemma Bound.lower {x : Stage ι H n} (u : Bound N t h R x) (e : m ≤ n) :
    Bound N t h R (Stage.lower H ι e x) := by
  intro i a ha
  rw [table,lower_in e x a ha]
  exact u i a (mem_Ico.mpr (by rw [mem_Ico] at ha;omega))

lemma Bound.inv {x : Stage ι H n} (u : Bound N t h R x) (ht : 0≤t) (hr : 0≤R)
    (hn : n+2 ≤ N) : Bound N t h R x⁻¹ := by
  intro i a ha
  exact (u.full ht hr).negative.fits i a (mem_Ico.mpr (by rw [mem_Ico] at ha;omega))

omit [DecidableEq ι] in
lemma Fixed.pad {v : Space ι} {x : Stage ι H m} (u : Fixed v x) (e : m ≤ n) :
    Fixed v (Stage.pad e x) := by
  intro a _
  change Torus.Invariant v (x.jet a)
  by_cases ha : a ∈ Ico 1 (m+2)
  · exact u a ha
  rw [x.valid.outside a ha]
  exact fun _ => rfl

lemma Fixed.lower {v : Space ι} {x : Stage ι H n} (u : Fixed v x) (e : m ≤ n) :
    Fixed v (Stage.lower H ι e x) := by
  intro a ha;rw [lower_in _ _ _ ha]
  exact u a (mem_Ico.mpr (by rw [mem_Ico] at ha;omega))

lemma Fixed.inv {v : Space ι} {x : Stage ι H n} (u : Fixed v x) : Fixed v x⁻¹ := by
  intro a ha y;rw [inv_jet,Pi.neg_apply,Pi.neg_apply,Pi.neg_apply,u a ha y]

theorem short_product (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    ∃ b : ℕ, ∀ (H : Radius) (t h R : ℝ), Range t H.val h R →
      ∀ m, m ≤ n → ∀ x y : Stage ι H m,
        Bound (n+2) t h R x → Bound (n+2) t h R y →
        Bound (n+2) t h (R^b) (x*y) ∧
        (∀ v, Fixed v x → Fixed v y → Fixed v (x*y)) := by
  obtain ⟨b,hb⟩ := uniform_effective ι n
  refine ⟨b,fun H t h R e m hm x y u w => ?_⟩
  have hr : 0 ≤ R := by linarith [e.large]
  obtain ⟨h₁,h₂⟩ := hb t H.val h R e x.jet y.jet (u.full e.pos.le hr) (w.full e.pos.le hr)
  have hh : Bound (n+2) t h (R^b) (pad hm x * pad hm y) := h₁.fits
  have he := hh.lower hm
  rw [map_mul,lower_pad,lower_pad] at he
  refine ⟨he,fun v hx hy => ?_⟩
  have a := hx.pad hm
  have c := hy.pad hm
  have hs : Fixed v (pad hm x * pad hm y) :=
    fun k _ => h₂ v (fun j hj => ⟨a j hj,c j hj⟩) k
  have hw := hs.lower hm
  rwa [map_mul,lower_pad,lower_pad] at hw

end HaefligerThurston.Prefix.Graded.Stage
