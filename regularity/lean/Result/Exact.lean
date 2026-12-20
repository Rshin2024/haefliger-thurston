import Pair.Answer
import Result.Models

/-! # Exact finite-order range in the common path fiber

For every positive codimension n and finite integer order r ≥ 2,
the first nonzero degree is n + max(2, ⌈n/(r−1)⌉).
The code writes the ceiling using natural number division.
The proof h is just the positivity argument to the common fiber type.
-/
noncomputable section
namespace RegularityProfile
open Cardinal CategoryTheory
open scoped Topology TensorProduct

theorem exact_first (n r : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r)
    (h : 1 ≤ (r : ℕ∞)) (x : Fiber r h n) :
    (∀ i : ℕ, i < n + max 2 ((n-1)/(r-1)+1) → Subsingleton (π_ i (Fiber r h n) x)) ∧
    Nontrivial (π_ (n + max 2 ((n-1)/(r-1)+1)) (Fiber r h n) x) ∧
    #(π_ (n + max 2 ((n-1)/(r-1)+1)) (Fiber r h n) x) = 2 ^ ℵ₀ := by
  obtain _ | d := r
  · omega
  let e := atFiniteFiber d n
  let a := PlainHaefliger.onHomotopy e x
  obtain ⟨h₀,h₁,h₂⟩ := ExactFinite.first n (d+1) hr hn (e x)
  refine ⟨fun i hi => (a i).subsingleton_congr.mpr (h₀ i hi), ?_,
    (Cardinal.mk_congr (a _)).trans h₂⟩
  rw [← not_subsingleton_iff_nontrivial, (a _).subsingleton_congr]
  exact not_subsingleton_iff_nontrivial.mpr h₁

theorem exact_rank (n r k : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r)
    (hk : k = n + max 2 ((n-1)/(r-1)+1))
    (h : 1 ≤ (r : ℕ∞)) (x : Fiber r h n) [Nontrivial (Fin k)] :
    Module.rank ℤ (Additive (π_ k (Fiber r h n) x)) = 2 ^ ℵ₀ ∧
    Module.rank ℚ (ℚ ⊗[ℤ] Additive (π_ k (Fiber r h n) x)) = 2 ^ ℵ₀ ∧
    ∃ L : ((ℕ → Bool) →₀ ℤ) →ₗ[ℤ] Additive (π_ k (Fiber r h n) x),
      Function.Injective L := by
  obtain _ | d := r
  · omega
  have h₂ : 2 ≤ k := hk.symm ▸ ((le_max_left _ _).trans (Nat.le_add_left _ n))
  obtain _|_|m := k
  · omega
  · omega
  let e := atFiniteFiber d n
  have rk := (transfer_rank m e x).trans
    (ExactFinite.integral_rank n (d+1) hr hn (e x) _ hk)
  obtain ⟨L,hL⟩ := ExactFinite.free_subgroup n (d+1) hr hn (e x) _ hk
  let u : Additive (π_ (m+2) (@PlainFiniteHaefliger.Framed ⟨d⟩ n) (e x)) ≃ₗ[ℤ]
      Additive (π_ (m+2) (@Framed (finite d) n) x) :=
    (HTFamily.M.pi_homeo m e x).toIntLinearEquiv.symm
  exact ⟨rk,(rationalize m x).trans rk,u.toLinearMap.comp L,u.injective.comp hL⟩

theorem exact_homology (n r : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r)
    (h : 1 ≤ (r : ℕ∞)) :
    (∀ i : ℕ, 0 < i → i < n + max 2 ((n-1)/(r-1)+1) →
      CategoryTheory.Limits.IsZero ((TopCat.toSSet.obj (TopCat.of (Fiber r h n))).homology
        (ModuleCat.of ℤ ℤ) i)) ∧
    Module.rank ℤ ↥((TopCat.toSSet.obj (TopCat.of (Fiber r h n))).homology
      (ModuleCat.of ℤ ℤ) (n + max 2 ((n-1)/(r-1)+1))) = 2 ^ ℵ₀ := by
  obtain _ | d := r
  · omega
  let e : TopCat.of (@Framed (finite d) n) ≅ TopCat.of (@PlainFiniteHaefliger.Framed ⟨d⟩ n) :=
    TopCat.isoOfHomeo (atFiniteFiber d n)
  let j := fun i => (SSet.homologyFunctor (ModuleCat.of ℤ ℤ) i).mapIso (TopCat.toSSet.mapIso e)
  constructor
  · intro i hi below
    exact (ExactFinite.homology_below n (d+1) hr hn i hi below).of_iso (j i)
  · exact (j _).toLinearEquiv.rank_eq.trans (ExactFinite.homology n (d+1) hr hn)

theorem first_possible (n r : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r)
    (h : 1 ≤ (r : ℕ∞)) (x : Fiber r h n) :
    Nontrivial (π_ (n+2) (Fiber r h n) x) ↔ n ≤ 2*(r-1) := by
  obtain _ | d := r
  · omega
  let e := atFiniteFiber d n
  rw [← not_subsingleton_iff_nontrivial, (PlainHaefliger.onHomotopy e x _).subsingleton_congr,
    not_subsingleton_iff_nontrivial]
  exact ExactFinite.add_two n (d+1) hr hn (e x)

theorem exact_through (n r N : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r)
    (h : 1 ≤ (r : ℕ∞)) (x : Fiber r h n) :
    (∀ i : ℕ, i ≤ N → Subsingleton (π_ i (Fiber r h n) x)) ↔
      N < n + max 2 ((n-1)/(r-1)+1) := by
  obtain ⟨lo,hi,_⟩ := exact_first n r hn hr h x
  constructor
  · intro vanish
    by_contra! le
    exact (not_subsingleton_iff_nontrivial.mpr hi) (vanish _ le)
  · exact fun below i hi => lo i (hi.trans_lt below)

theorem exact_extensions_at (n r N : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r)
    (h : 1 ≤ (r : ℕ∞)) :
    (∀ i : ℕ, i ≤ N → ∀ f : C(Sphere i,Fiber r h n), Bounds f) ↔
      N < n + max 2 ((n-1)/(r-1)+1) := by
  obtain _ | d := r
  · omega
  let e := atFiniteFiber d n
  exact ⟨fun h₁ => (ExactFinite.extension_iff n (d+1) N hr hn).mp (carry_fill e.symm h₁),
    fun h₁ => carry_fill e ((ExactFinite.extension_iff n (d+1) N hr hn).mpr h₁)⟩

theorem exact_spheres (n r k : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r)
    (hk : k = n + max 2 ((n-1)/(r-1)+1)) (h : 1 ≤ (r : ℕ∞)) :
    ∃ f : (ℕ → Bool) → C(Sphere k,Fiber r h n),
      (∀ a b, a ≠ b → ¬(f a).Homotopic (f b)) ∧ ∀ a, ¬Bounds (f a) := by
  obtain _ | d := r
  · omega
  subst k
  obtain ⟨F,hF,he⟩ := ExactFinite.spheres n (d+1) hr hn
  exact transfer_family (atFiniteFiber d n) F hF he

theorem change_of_order (n r k : ℕ) (hn : 2 ≤ n) (hr : 2 ≤ r)
    (hk : k = n + max 2 ((n-1)/(r-1)+1)) (h : 1 ≤ (r : ℕ∞)) :
    ∃ f : (ℕ → Bool) → C(Sphere k,Fiber r h n),
      (∀ a b, a ≠ b → ¬(f a).Homotopic (f b)) ∧
      ∀ a, ¬Bounds (f a) ∧
        (∀ g : C(Sphere k,Fiber ⊤ le_top n),
          ¬(f a).Homotopic ((forget (hr:=h) (hs:=le_top) le_top n).comp g)) ∧
        Bounds ((forget (hr:=le_rfl) (hs:=h) h n).comp (f a)) ∧
        ∀ s : ℕ, 2 ≤ s → k < n + max 2 ((n-1)/(s-1)+1) →
          ∀ hs : 1 ≤ (s : ℕ∞), ∀ he : (s : ℕ∞) ≤ (r : ℕ∞),
            Bounds ((forget (hr:=hs) (hs:=h) he n).comp (f a)) := by
  obtain ⟨f,distinct,big⟩ := exact_spheres n r k (by omega) hr hk h
  have h₀ : 0 < n := by omega
  refine ⟨f,distinct,fun a => ⟨big a,?_,one_fill n h₀ k k le_rfl _,?_⟩⟩
  · intro g he
    have le : k ≤ 2*n := hk.le.trans (HTPair.firstDegree_le n r hr hn)
    have h₁ : Bounds g := smooth_fill n h₀ k le g
    exact big a ((h₁.post _).homotopic he)
  · intro s hs lt q he
    exact (exact_extensions_at n s k (by omega) hs q).mpr lt k le_rfl _

#print axioms exact_first
#print axioms exact_rank
#print axioms exact_homology
#print axioms first_possible
#print axioms exact_through
#print axioms exact_extensions_at
#print axioms exact_spheres
#print axioms change_of_order

end RegularityProfile
