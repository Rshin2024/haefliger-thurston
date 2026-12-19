import WallOneStep

/-! To prove the restriction statement for arbitrary labels, set
the size test to be vacuous while retaining exact symmetries. -/
noncomputable section
namespace HaefligerThurston.Fourier.Center
open Smooth Prefix Prefix.Graded Prefix.Torus Wall Wall.Tuples
open HaefligerThurston.Refinement.Tuples
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n m N p r k M : ℕ}

open AffinePlot.Sheets
variable {G : Type} [Monoid G] {l q : ℕ}


def WSym (π : Projection ι G) (S : Set (Space ι)) :=
  {g : G | ∃ f, π.ρ f = g ∧ commutes S (action f)}

lemma witness_off (s : Schedule ι H N) (π : Projection ι G) (e : ¬s.Live 0)
    {U : Set G} (g : U ⊆ WSym π s.sym) (k : ℕ) : (s.actual π).good k U := by
  intro x hx y hy
  obtain ⟨a,q,v⟩ := g hx
  obtain ⟨b,r,w⟩ := g hy
  have z : ¬ s.Live k := fun u => e (s.live_mono (Nat.zero_le k) u)
  exact ⟨1,1,s.formal_one k,⟨a,q,v,fun u => (z u).elim⟩,
    ⟨b,r,w,fun u => (z u).elim⟩⟩

lemma witness_sym (s : Schedule ι H N) (π : Projection ι G)
    {U : Set G} (g : (s.actual π).good k U) : U ⊆ WSym π s.sym := by
  intro x hx
  obtain ⟨_,_,_,⟨a,t,w,_⟩,_⟩ := g x hx x hx
  exact ⟨a,t,w⟩

lemma switch (s : Schedule ι H N) (S : Set (Space ι)) :
    ∃ w : Schedule ι H N, w.t = s.t ∧ w.sym = S ∧ ¬ w.Live 0 := by
  let R := max s.R (2/s.t)
  have a : Graded.Range s.t H.val s.h R :=
    ⟨s.pos,s.unit,s.limits.inner,s.limits.outer,
      s.limits.allowance.trans (le_max_left _ _),s.limits.large.trans (le_max_left _ _)⟩
  let w : Schedule ι H N := ⟨s.t,s.h,R,a,S⟩
  refine ⟨w,rfl,rfl,?_⟩
  intro u
  have e := w.bound_mono (Nat.zero_le 1)
  rw [w.bound_zero] at e
  have d : 2 ≤ w.t*w.R := by
    rw [mul_comm];exact (div_le_iff₀ w.pos).mp (le_max_right _ _)
  exact (one_lt_two : (1:ℝ)<2).not_ge ((d.trans (mul_le_mul_of_nonneg_left e w.pos.le)).trans u)

lemma labels_all (s : Schedule ι H N) (z : ¬s.Live 0) (k p : ℕ)
    (i : (formalResolution ι H N).index) :
    ((formalResolution ι H N).labels s p).ok k i ↔
      (formalResolution ι H N).height i ≤ p ∧
      Supports s.sym ((formalResolution ι H N).assigned i) := by
  rw [StageData.active]
  exact ⟨fun v => ⟨v.1.1,v.2⟩,
    fun v => ⟨⟨v.1,idle_resolution s p le_rfl z _ i⟩,v.2⟩⟩

end HaefligerThurston.Fourier.Center
