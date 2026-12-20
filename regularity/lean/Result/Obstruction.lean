import Result.Critical
import Orbit.GResult

/-! # The nonzero groups and sphere maps in every higher finite order

The integer d is one less than the finite differentiability order.
The first nonzero degree is the same at all basepoints. Its existence
does not presuppose an exact formula at small codimension. -/

noncomputable section
namespace RegularityProfile
open Cardinal
open scoped Topology TensorProduct

theorem first_obstruction (d n : ℕ) (hd : 0 < d) (hn : 2 ≤ n) :
    ∃ k : ℕ, n+2 ≤ k ∧ k ≤ 2*n ∧
      (∀ x : @Framed (finite d) n, ∀ i : ℕ, i < k →
          Subsingleton (π_ i (@Framed (finite d) n) x)) ∧
      (∀ x : @Framed (finite d) n, Nontrivial (π_ k (@Framed (finite d) n) x)) ∧
      (∀ i : ℕ, i < k → ∀ f : C(Sphere i,@Framed (finite d) n), Bounds f) ∧
      ∃ f : C(Sphere k,@Framed (finite d) n), ¬Bounds f := by
  obtain ⟨b,hb,hle,_,_,h₀,h₁,h₂,h₃⟩ := HTOrbit.G.first_failure n (d+1) (by omega) hn
  let e := atFiniteFiber d n
  let a (x : @Framed (finite d) n) := PlainHaefliger.onHomotopy e x
  refine ⟨n+b,by omega,by omega,?_,?_,?_,?_⟩
  · exact fun x i hi => (a x i).subsingleton_congr.mpr (h₀ (e x) i hi)
  · intro x
    rw [← not_subsingleton_iff_nontrivial, (a x (n+b)).subsingleton_congr]
    exact not_subsingleton_iff_nontrivial.mpr (h₁ (e x))
  · intro i hi
    have h : Fill (@PlainFiniteHaefliger.Framed ⟨d⟩ n) i :=
      fun j hj => h₂ j (hj.trans_lt hi)
    exact carry_fill e h i le_rfl
  · by_contra! hall
    apply h₃
    have fill : Fill (@Framed (finite d) n) (n+b) := by
      intro i hi
      rcases hi.eq_or_lt with rfl|hlt
      · exact hall
      have h : Fill (@PlainFiniteHaefliger.Framed ⟨d⟩ n) i :=
        fun j hj => h₂ j (hj.trans_lt hlt)
      exact carry_fill e h i le_rfl
    exact carry_fill e.symm fill _ le_rfl

theorem obstruction_map (d n : ℕ) (hd : 0 < d) (hn : 2 ≤ n) :
    ∃ k : ℕ, n+2 ≤ k ∧ k ≤ 2*n ∧
      ∃ f : C(Sphere k,@Framed (finite d) n), ¬Bounds f ∧
        (∀ g : C(Sphere k,Fiber ⊤ le_top n),
          ¬f.Homotopic ((forget (hr:=(finite d).pos) (hs:=le_top) le_top n).comp g)) ∧
        Bounds ((forget (hr:=le_rfl) (hs:=(finite d).pos) (finite d).pos n).comp f) := by
  obtain ⟨k,hk,hk',_,_,_,f,hf⟩ := first_obstruction d n hd hn
  have h₀ : 0 < n := by omega
  refine ⟨k,hk,hk',f,hf,?_,one_fill n h₀ k k le_rfl _⟩
  intro g h
  have h₁ : Bounds g := smooth_fill n h₀ k hk' g
  exact hf ((h₁.post _).homotopic h)

theorem plane (d : ℕ) (hd : 0 < d) (x : @Framed (finite d) 2) :
    (∀ i : ℕ, i < 4 → Subsingleton (π_ i (@Framed (finite d) 2) x)) ∧
    Nontrivial (π_ 4 (@Framed (finite d) 2) x) ∧
    #(π_ 4 (@Framed (finite d) 2) x) = 2 ^ ℵ₀ ∧
    Module.rank ℚ (ℚ ⊗[ℤ] Additive (π_ 4 (@Framed (finite d) 2) x)) = 2 ^ ℵ₀ := by
  let e := atFiniteFiber d 2
  let a := PlainHaefliger.onHomotopy e x
  obtain ⟨h₀,h₁,h₂,h₃,_⟩ := HTOrbit.G.plane_all (d+1) (by omega) (e x)
  refine ⟨fun i hi => (a i).subsingleton_congr.mpr (h₀ i hi), ?_,
    (Cardinal.mk_congr (a 4)).trans h₂,
    (rationalize 2 x).trans ((transfer_rank 2 e x).trans h₃)⟩
  rw [← not_subsingleton_iff_nontrivial, (a 4).subsingleton_congr]
  exact not_subsingleton_iff_nontrivial.mpr h₁

theorem plane_spheres (d : ℕ) (hd : 0 < d) :
    ∃ f : (ℕ → Bool) → C(Sphere 4,@Framed (finite d) 2),
      (∀ a b, a ≠ b → ¬(f a).Homotopic (f b)) ∧
      ∀ a, ¬Bounds (f a) ∧
        (∀ g : C(Sphere 4,Fiber ⊤ le_top 2),
          ¬(f a).Homotopic ((forget (hr:=(finite d).pos) (hs:=le_top) le_top 2).comp g)) ∧
        Bounds ((forget (hr:=le_rfl) (hs:=(finite d).pos) (finite d).pos 2).comp (f a)) := by
  obtain ⟨F,hF,he⟩ := HTOrbit.G.plane_spheres_all (d+1) (by omega)
  obtain ⟨f,distinct,big⟩ := transfer_family (atFiniteFiber d 2) F hF he
  refine ⟨f,distinct,fun a => ⟨big a,?_,one_fill 2 (by decide) 4 4 le_rfl _⟩⟩
  intro g h
  have h₁ : Bounds g := smooth_fill 2 (by decide) 4 (by decide) g
  exact big a ((h₁.post _).homotopic h)

#print axioms first_obstruction
#print axioms obstruction_map
#print axioms plane
#print axioms plane_spheres

end RegularityProfile
