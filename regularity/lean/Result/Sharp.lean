import Uniform.Classification
import Peak.Main
import Peak.GThreshold
import Peak.MLocal

/-! # The exact first failure and change of regularity

The fiber uses the same order parameter as the two endpoint theorems.
The order is d+1 in formulas involving d. -/

noncomputable section
namespace RegularityProfile
open Cardinal
open scoped Topology TensorProduct

theorem finite_lower (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    (x : @Framed (finite d) n) (i : ℕ) (hi : i ≤ n+(n-1)/d) :
    Subsingleton (π_ i (@Framed (finite d) n) x) := by
  apply (PlainHaefliger.onHomotopy (atFiniteFiber d n) x i).subsingleton_congr.mpr
  exact HTRange.connectivity n (d+1) (by omega) hn _ i hi

theorem finite_fill (d n : ℕ) (hd : 0 < d) (hn : 0 < n) :
    Fill (@Framed (finite d) n) (n+(n-1)/d) := by
  apply carry_fill (atFiniteFiber d n)
  exact fun i hi f => HTRange.extension n (d+1) (by omega) hn i hi f

theorem sharp (d n : ℕ) (hd : 0 < d) (hn : 2*d ≤ n)
    (x : @Framed (finite d) n) :
    (∀ i : ℕ, i < n+((n-1)/d+1) → Subsingleton (π_ i (@Framed (finite d) n) x)) ∧
    Nontrivial (π_ (n+((n-1)/d+1)) (@Framed (finite d) n) x) ∧
    #(π_ (n+((n-1)/d+1)) (@Framed (finite d) n) x) = 2 ^ ℵ₀ := by
  let e := atFiniteFiber d n
  let a := PlainHaefliger.onHomotopy e x
  obtain ⟨h₀,h₁,h₂⟩ := SharpRange.first n (d+1) (by omega) hn (e x)
  refine ⟨fun i hi => (a i).subsingleton_congr.mpr (h₀ i hi), ?_, ?_⟩
  · rw [← not_subsingleton_iff_nontrivial,(a (n+((n-1)/d+1))).subsingleton_congr]
    exact not_subsingleton_iff_nontrivial.mpr h₁
  · exact (Cardinal.mk_congr (a (n+((n-1)/d+1)))).trans h₂

theorem sharp_rank (d n : ℕ) (hd : 0 < d) (hn : 2*d ≤ n)
    (x : @Framed (finite d) n) (k : ℕ) (hk : k = n+((n-1)/d+1))
    [Nontrivial (Fin k)] :
    Module.rank ℚ (ℚ ⊗[ℤ] Additive (π_ k (@Framed (finite d) n) x)) = 2 ^ ℵ₀ := by
  have hnk : n ≤ k := hk.symm ▸ Nat.le_add_right n ((n-1)/d+1)
  obtain _|_|m := k
  · omega
  · omega
  exact (rationalize m x).trans ((transfer_rank m (atFiniteFiber d n) x).trans
    (SharpRange.integral_rank n (d+1) (by omega) hn _ _ hk))

theorem exact_extensions (d n N : ℕ) (hd : 0 < d) (hn : 2*d ≤ n) :
    (∀ i : ℕ, i ≤ N → ∀ f : C(Sphere i,@Framed (finite d) n), Bounds f) ↔
      N < n+((n-1)/d+1) := by
  let e := atFiniteFiber d n
  constructor
  · intro h
    exact (Peak.G.extension_through_iff n (d+1) N (by omega) hn).mp
      (carry_fill e.symm h)
  · intro h i hi
    exact finite_fill d n hd (by omega) i (by omega)

theorem sharp_family (d n : ℕ) (hd : 0 < d) (hn : 2*d ≤ n)
    (k : ℕ) (hk : k = n+((n-1)/d+1)) :
    ∃ f : (ℕ → Bool) → C(Sphere k,@Framed (finite d) n),
      (∀ a b, a ≠ b → ¬(f a).Homotopic (f b)) ∧ ∀ a, ¬ Bounds (f a) := by
  obtain ⟨F,hF,he⟩ := SharpRange.spheres n (d+1) (by omega) hn k hk
  exact transfer_family (atFiniteFiber d n) F hF he

theorem change_regularities (d n : ℕ) (hd : 0 < d) (hn : 2*d ≤ n)
    (k : ℕ) (hk : k = n+((n-1)/d+1)) :
    ∃ f : (ℕ → Bool) → C(Sphere k,@Framed (finite d) n),
      (∀ a b, a ≠ b → ¬(f a).Homotopic (f b)) ∧
      ∀ a, ¬Bounds (f a) ∧
        (∀ g : C(Sphere k,Fiber ⊤ le_top n),
          ¬(f a).Homotopic ((forget (hr:=(finite d).pos) (hs:=le_top) le_top n).comp g)) ∧
        Bounds ((forget (hr:=le_rfl) (hs:=(finite d).pos) (finite d).pos n).comp (f a)) ∧
        ∀ c : ℕ, 0 < c → k ≤ n+(n-1)/c →
          ∀ h : (finite c).val ≤ (finite d).val,
            Bounds ((forget (hr:=(finite c).pos) (hs:=(finite d).pos) h n).comp (f a)) := by
  obtain ⟨f,distinct,big⟩ := sharp_family d n hd hn k hk
  have h₀ : 0 < n := by omega
  refine ⟨f,distinct,fun a => ⟨big a,?_,one_fill n h₀ k k le_rfl _,?_⟩⟩
  · intro g h
    have := Nat.div_le_self (n-1) d
    have h₁ : Bounds g := smooth_fill n h₀ k (by omega) g
    exact big a ((h₁.post _).homotopic h)
  · intro c hc hkc h
    exact finite_fill c n hc h₀ k hkc _

#print axioms finite_lower
#print axioms finite_fill
#print axioms sharp
#print axioms sharp_rank
#print axioms exact_extensions
#print axioms sharp_family
#print axioms change_regularities

end RegularityProfile
