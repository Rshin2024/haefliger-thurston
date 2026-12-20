import FiniteCritical.OverlapEstimate
import FiniteCritical.WordRatio

/-!
# The ordered product and the extraction of a finite word

The order is reversed in the list representing Q_N = V_N ⋯ V₁.
The same reversal is used for the list of moved fragments.
-/

noncomputable section
namespace Critical.Overlap
open Metric Equiv FiniteOrderTools.Rapid

variable {N : ℕ}

lemma telescope_prod {G : Type*} [Group G] (u : Fin (N+1) → G) (v : Fin N → G)
    (h : ∀ i, u i.succ = v i * u i.castSucc) :
    ((List.finRange N).reverse.map v).prod * u 0 = u (Fin.last N) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ_last, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons, List.prod_cons, mul_assoc,
      ← List.map_reverse, List.map_map]
    have e := ih (fun j => u j.castSucc) (v ∘ Fin.castSucc) (fun j => h j.castSucc)
    exact (congrArg (fun y => v (Fin.last n) * y) e).trans (h (Fin.last n)).symm

lemma telescope_sum {V : Type*} [AddCommGroup V] (f : Fin (N+1) → V) :
    ∑ i : Fin N, (f i.succ - f i.castSucc) = f (Fin.last N) - f 0 := by
  rw [Finset.sum_sub_distrib]
  have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  exact sub_eq_sub_iff_add_eq_add.mpr ((add_comm ..).trans (h.trans (add_comm ..)))

variable {X : Type*} {g : Fin N → Perm X} {Q : Fin (N+1) → Perm X}

lemma fragment_total (Q : Fin (N+1) → Perm X) (h : Q 0 = 1) :
    ((List.finRange N).reverse.map (fragment Q)).prod = Q (Fin.last N) := by
  have p (i : Fin N) : Q i.succ = fragment Q i * Q i.castSucc := by
    change _ = (Q i.succ * (Q i.castSucc)⁻¹) * Q i.castSucc
    rw [inv_mul_cancel_right]
  simpa only [h,mul_one] using telescope_prod Q (fragment Q) p

lemma transport_total (g : Fin N → Perm X) (Q : Fin (N+1) → Perm X) :
    ((List.finRange N).reverse.map (Word.moved g (fragment Q))).prod = path g Q (Fin.last N) := by
  have h := telescope_prod (path g Q) (Word.moved g (fragment Q)) (path_succ g Q)
  rw [path_zero] at h
  exact (mul_one _).symm.trans h

theorem path_short {P : Perm X → Prop} (h : ∀ i, P (transport g Q i))
    (j : Fin (N+1)) : Word.Short P j.val (path g Q j) := by
  induction j using Fin.induction with
  | zero =>
    rw [path_zero]
    exact Word.Short.one _ _
  | succ i ih =>
    have e := (Word.Short.of (h i)).mul ih
    rw [Nat.add_comm] at e
    rw [path_succ]
    exact e

def actorList (g : Fin N → Perm X) : List (Perm X) :=
  (List.finRange N).map (fun i => (g i)⁻¹)

theorem ratio_word {P : Perm X → Prop} (hq : Q 0 = 1)
    (hf : ∀ i, P (fragment Q i)) (ht : ∀ i, P (transport g Q i)) :
    Word.Rep (Word.Short P (N+2)) (actorList g) (2*N)
      (Q (Fin.last N) * (path g Q (Fin.last N) : Perm X)⁻¹) := by
  have h := Word.ratios_rep (List.finRange N).reverse g (fragment Q) P (actorList g)
    (fun i hi => ⟨hf i, ht i, List.mem_map.mpr ⟨i,List.mem_reverse.mp hi,rfl⟩⟩)
  rw [fragment_total Q hq, transport_total, List.length_reverse,List.length_finRange] at h
  exact h

section Normed
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {r : ℕ} {R a : ℝ} {g : Fin N → Perm Y} {Q : Fin (N+1) → Perm Y}

theorem Actors.valid (h : Actors g r R) : ∀ f ∈ actorList g, Actor R f := by
  intro f hf
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
  exact (h.fixed i).inv

def wordFactor (N r : ℕ) := (((N+2 : ℕ) : ℝ)+1) * letterCost r

lemma wordFactor_pos (N r : ℕ) : 0 < wordFactor N r := by
  have hc := letter_pos r
  unfold wordFactor
  positivity

theorem path_unit (ha : 0 ≤ a) (hs : wordFactor N r * a ≤ 1)
    (ht : ∀ i, Small r 1 a (transport g Q i)) (j : Fin (N+1)) :
    Small r 1 1 (path g Q j) := by
  have h := (path_short ht j).weaken (show j.val ≤ N+2 by omega)
  exact (small_short ha hs h).mono le_rfl hs

theorem ratio_small (hq : Q 0 = 1) (ha : 0 ≤ a) (hs : wordFactor N r * a ≤ 1)
    (hf : ∀ i, Small r 1 a (fragment Q i)) (ht : ∀ i, Small r 1 a (transport g Q i)) :
    Word.Rep (Small r 1 (wordFactor N r * a)) (actorList g) (2*N)
      (Q (Fin.last N) * (path g Q (Fin.last N) : Perm Y)⁻¹) :=
  (ratio_word hq hf ht).mono (fun _ b => small_short ha hs b) (fun _ b => b) le_rfl

/-- A pointwise bound on the sum of all increments controls the final
C^r displacement. Only finitely many actual maps enter this calculation. -/
theorem path_by_increments (hp : ∀ j, Small r 1 1 (path g Q j))
    (B : Fin N → Y → ℝ)
    (hb : ∀ x, ∑ i, B i x ≤ a)
    (hi : ∀ i : Fin N, ∀ x, At
      ((path g Q i.succ : Y → Y) - (path g Q i.castSucc : Y → Y)) r x (B i x)) :
    Small r 1 a (path g Q (Fin.last N)) := by
  have hf := hp (Fin.last N)
  refine ⟨hf.supp,hf.regular,hf.back,fun x k hk => ?_⟩
  let d (i : Fin N) := (path g Q i.succ : Y → Y) - (path g Q i.castSucc : Y → Y)
  have eq : (path g Q (Fin.last N) : Y → Y) - id = ∑ i, d i := by
    have h := telescope_sum (fun j => (path g Q j : Y → Y))
    rw [path_zero] at h
    exact h.symm
  have reg (i : Fin N) : ContDiff ℝ k (d i) :=
    Calculus.lower ((hp i.succ).regular.sub (hp i.castSucc).regular) hk
  rw [eq, iteratedFDeriv_sum_apply (f:=d) (fun i _ => (reg i).contDiffAt)]
  exact (norm_sum_le _ _).trans
    ((Finset.sum_le_sum (fun i _ => hi i x k hk)).trans (hb x))

variable [NeZero N] {I : Type*} {M : ℕ} {K θ C ε : ℝ} {E : Set Y}
    {P : Grid I (enlarge g E) r M K} {p : I → Fin N → ℝ} {h : Y → Y}

/-- Formula (21). Its coefficient involves only the uniform constants K,C
and the differentiability order, not the number of maps, cubes or θ. -/
theorem Rows.final_size (z : Rows P p h Q) (w : Weights P g p θ)
    (b : Actors g r R) (hr : 1 ≤ r) (hc : 0 ≤ C) (he : 0 ≤ ε)
    (hh : Flat E h r (C*ε)) (hO : (enlarge g E)ᶜ.Nonempty)
    (hD : ∀ y, depth E y ≤ 3) (hs : Safe N r 2 C ε 3 K)
    (ht : coarseCost r M K * (C*ε) ≤ 1) (hp : ∀ j, Small r 1 1 (path g Q j)) :
    Small r 1 ((overlapCost r K * C) * θ * ε) (path g Q (Fin.last N)) := by
  let B (i : Fin N) (x : Y) := overlapCost r K * (C*ε) * mass P p i (argument g Q i x)
  have m := z.control w hr hh hc he (b.bilip hr)
  refine path_by_increments hp B (fun x => ?_)
    (fun i x => z.increment_at w b (subset_enlarge ..) hO hh ht i x (hp i.castSucc))
  unfold B mass
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (m.weighted w hO hD hs x)
    (mul_nonneg (overlapCost_nonneg r P.constant) hh.nonneg)).trans
  exact le_of_eq (by ring)

end Normed
end Critical.Overlap
