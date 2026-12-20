import Peak.MPlain
import Peak.MGroup
import Peak.MBudget

/-! # The standalone alternating bar formulation from independent families -/
noncomputable section
namespace PeakTorus
open Peak

private theorem small {n r : ℕ} {ε δ : ℝ} {f : Map n}
    (h : Critical.Small r 1 ε f) (he : ε < δ) : Small r δ f := by
  have hs (x : Space n) (hx : 1 < ‖x‖) : f x = x :=
    h.supp x (by simpa using hx)
  exact ⟨⟨h.regular,h.back,1,hs⟩,hs,fun j hj x => (h.size x j hj).trans_lt he⟩

private theorem control {d : Shape} {f : D d} (h : Diffeo (d.d+1) f) : ∃ C, ctrl C f := by
  obtain ⟨hf,hb,R,hs⟩ := h
  exact G.has_ctrl f ⟨R,fun x hx => hs x (by simpa using hx)⟩ hf hb

private theorem cycle {n p : ℕ} (a : Fin p → Map n)
    (h : ∀ i j, a i * a j = a j * a i) :
    Cycle a := by
  cases p with
  | zero => trivial
  | succ p => exact G.bd_torus a h

private theorem uniform {d : Shape} {k : ℕ} (a : Fin k → Fin (d.p+1) → D d)
    (h : ∀ j i, Diffeo (d.d+1) (a j i)) :
    ∃ C : ℕ, ∀ j i, ctrl C (a j i) := by
  have point (j : Fin k) (i : Fin (d.p+1)) : ∃ N : ℕ, ctrl N (a j i) := by
    obtain ⟨A,hA⟩ := control (d:=d) (h j i)
    obtain ⟨N,hN⟩ := exists_nat_ge A
    exact ⟨N, hA.1.mono hN hN, hA.2.mono hN hN⟩
  choose N hN using point
  let C := Finset.univ.sup (fun ji : Fin k × Fin (d.p+1) => N ji.1 ji.2)
  refine ⟨C,fun j i => ?_⟩
  have e : (N j i : ℝ) ≤ (C : ℝ) := Nat.cast_le.mpr
    (Finset.le_sup (f:=fun ji : Fin k × Fin (d.p+1) => N ji.1 ji.2) (Finset.mem_univ (j,i)))
  exact ⟨(hN j i).1.mono e e, (hN j i).2.mono e e⟩

theorem answer_of_family (h : ∀ d : Shape, M.IndependentFamily d) : Statement := by
  intro r n p hr hlo hhi δ hδ
  obtain _|r := r
  · omega
  change 2 * r ≤ n at hlo
  change n ≤ p * r at hhi
  have hr' : 0 < r := by omega
  have hp : 2 ≤ p := by
    by_contra! h
    exact (Nat.mul_lt_mul_of_pos_right h hr').not_ge (hlo.trans hhi)
  let d : Shape := ⟨n,r,p,hr',hlo,hhi,hp⟩
  obtain ⟨v,w,hv,hw,hs,hb,hsize⟩ := M.budget (d:=d) (δ/2) (half_pos hδ)
  have he : w 0 < δ := (hs.le_tsum 0 (fun j _ => (hw j).le)).trans_lt
    ((hb.trans (min_le_left _ _)).trans_lt (half_lt_self hδ))
  obtain ⟨F,hsmall,hsep,hi⟩ := h d (v 0) (hv 0)
  have hc (b : M.Branch) (i j : Fin d.p) : F b i * F b j = F b j * F b i := by
    by_cases h : i = j
    · rw [h]
    exact M.commuting (hsep b i j h)
  refine ⟨F,?_,hsep,hc,fun b => cycle (F b) (hc b),?_⟩
  · intro b i
    obtain ⟨hf,hfi⟩ := hsize 0 _ (hsmall b i)
    exact ⟨small hf he,small hfi he⟩
  intro l t ht z hz k u a ha eq
  obtain ⟨i,hzi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! e
    exact hz (funext e)
  obtain ⟨C,hC⟩ := uniform (d:=d) a ha
  exact hi l t ht z i hzi k u C ⟨a,hC,eq⟩

#print axioms answer_of_family

end PeakTorus
