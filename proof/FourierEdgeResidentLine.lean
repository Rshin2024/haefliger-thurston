import FourierEdgeResident
/-!
# Each supported multiplier and every partial product has a trivial exterior
-/
noncomputable section
namespace HaefligerThurston.Fourier.Edge
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ} {g h : Lifts ι}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {E U V : Set (Graph.Ω ι)}

namespace Solo
open Summation
open scoped commutatorElement
variable {J : ℕ} {P : Rapid.Estimate (Space ι) 1 J}
  {a : Block ι} {f : Rapid.Diff (Space ι)} {L : Word (Lifts ι)} {K : ℕ→ℝ}


variable [Nonempty ι]

theorem commutator (ha : NN A) (c : 3≤k) (l : Ready d (rates A k))
    (u : Small E d A g) (v : Small E d A h) :
    Small E d (rates A 3) ⁅g,h⁆ ∧ Fills E d (triCost (rates A k)) 5 (edge ⁅g,h⁆) := by
  have p := l.lower
  have q := l.upper
  have u₀ : Small E d (rates A 0) g := u
  have v₀ : Small E d (rates A 0) h := v
  have il := l.less (le_rates A k)
  have i := u₀.invert ha p q il
  have j := v₀.invert ha p q il
  have x := u₀.product v₀ ha p q
  have y := x.product i ha p q
  have z := y.product (j.forward p (by decide : 1≤2)) ha p q
  refine ⟨z,?_⟩
  have g' := u.step p (le_rates A k)
  have h' := v.step p (le_rates A k)
  have i' := i.forward p (by omega : 1≤k)
  have j' := j.forward p (by omega : 1≤k)
  have a := relation l g' h' (x.forward p (by omega))
  have b := relation l (x.forward p (by omega)) i' (y.forward p (by omega))
  have f := relation l (y.forward p (by omega)) j' (z.forward p c)
  have rg : Small E d (rates A k) (g*g⁻¹) := by rw [mul_inv_cancel];exact .id l.nn p _
  have rh : Small E d (rates A k) (h*h⁻¹) := by rw [mul_inv_cancel];exact .id l.nn p _
  have t := ((relation l g' i' rg).add (relation l h' j' rh)).sub ((a.add b).add f)
  rw [mul_inv_cancel,mul_inv_cancel,line_one] at t
  convert t using 1
  rw [commutatorElement_def]
  abel

theorem product (ha : NN A) (l : Ready d (rates A k))
    (hk : L.length+3≤k) (u : ∀ t∈L, Small E d A t.1 ∧ Small E d A t.2) :
    Small E d (rates A (L.length+3)) (val L) ∧
      Fills E d (triCost (rates A k)) (L.length*6) (edge (val L)) := by
  induction L with
  | nil =>
    rw [val,line_one]
    exact ⟨.id (rates_nn ha _) l.lower _,.zero⟩
  | cons t L ih =>
    rw [List.length_cons] at hk
    have w := u t List.mem_cons_self
    obtain ⟨h,c⟩ := commutator ha (by omega) l w.1 w.2
    obtain ⟨a,b⟩ := ih (by omega) (fun x e => u x (List.mem_cons_of_mem _ e))
    have p := (h.forward l.lower (Nat.le_add_left _ L.length)).product a ha l.lower l.upper
    have e := relation l (h.forward l.lower (by omega)) (a.forward l.lower (by omega))
      (p.forward l.lower (by omega))
    rw [val,List.length_cons]
    refine ⟨?_,?_⟩
    · rwa [show L.length+1+3=L.length+3+1 by omega]
    · have h := (c.add b).sub e
      rw [show 5+L.length*6+1=(L.length+1)*6 by omega] at h
      convert h using 1
      abel

theorem fill_line (ι : Type) [Fintype ι] [Nonempty ι] (ha : NN A) (he : 0<ε) :
    ∃ (M : ℕ) (K B : ℕ→ℝ), Budget K B ∧
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ E V : Set (Graph.Ω ι), Margin ε E V →
      ∀ g : Lifts ι, Fixed E g → Bound (δ^18) A g →
        ControlledFill V δ K B M (edge g) := by
  obtain ⟨M,K,B,hK,hB,q⟩ := factor ι ha he
  refine ⟨M*6,condition K (M+3),triCost (rates B (M+3)),
    ⟨fun n => positive_limits hK _,tri_nn (rates_nn hB _)⟩,?_⟩
  filter_upwards [positive,q,ready_early B hK (M+3)] with δ hd e l
  intro E V m g h b
  obtain ⟨v,hv,rfl,u⟩ := e E V m g h b
  obtain ⟨C,hc,p,a⟩ := capped hB hd u
  exact ⟨_,tri_nn (rates_nn hc _),agrees p _,(product hc (l C hc p)
    (Nat.add_le_add_right hv 3) a).2.longer (Nat.mul_le_mul_right _ hv)⟩
end Solo

end HaefligerThurston.Fourier.Edge
