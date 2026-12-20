import FiniteCritical.ComponentRelative
import FiniteCritical.WordCorollary

/-!
# Lift a bounded word to the based path group

All moving entries are joined to the identity by their straight paths.
A single estimate on the signed length keeps the product of bracket
paths in the same convex neighborhood as the given small path.
-/

noncomputable section
namespace Critical.Component

open Equiv Metric
open scoped commutatorElement unitInterval

variable {G H : Type*} [Group G] [Group H]

theorem map_eval (f : G →* H) (ps : List (G × G)) :
    f (Word.eval ps) = Word.eval (ps.map fun p => (f p.1,f p.2)) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [Word.eval_cons,map_mul,map_commutatorElement,ih,List.map_cons,Word.eval_cons]

theorem eval_mem (ps : List (G × G)) : Word.eval ps ∈ commutator G := by
  induction ps with
  | nil => exact (commutator G).one_mem
  | cons p ps ih =>
    exact (commutator G).mul_mem
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top p.1) (Subgroup.mem_top p.2)) ih

theorem short_comm {P : G → Prop} {x y : G} (hx : P x) (hy : P y) :
    Word.Short P 4 ⁅x,y⁆ := by
  rw [commutatorElement_def]
  have a := Word.Short.of hx
  have b := Word.Short.of hy
  exact ((a.mul b).mul a.inv).mul b.inv

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {r : ℕ} {a R : ℝ}

def Lift (p : Paths E r) : Prop :=
  ∃ ps : List (Paths E r × Paths E r), Relative p (Word.eval ps)

theorem Lift.mul {p q : Paths E r} (h : Lift p) (k : Lift q) : Lift (p*q) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  exact ⟨u++v, by rw [Word.eval_append]; exact hu.mul hv⟩

theorem lift_prod (l : List (Paths E r)) (h : ∀ p ∈ l, Lift p) : Lift l.prod := by
  induction l with
  | nil => exact ⟨[],Relative.refl _⟩
  | cons p l ih =>
    exact (h _ List.mem_cons_self).mul (ih (fun q hq => h _ (List.mem_cons_of_mem _ hq)))

variable [Nontrivial E]

theorem lift_pairs (hr : 1 ≤ r) (ha : a < 1) (ps : List (Perm E × Perm E))
    (hp : ∀ p ∈ ps, Small r R a p.1 ∧ Small r R a p.2) :
    ∃ ls : List (Paths E r × Paths E r),
      evaluate E r 1 (Word.eval ls) = Word.eval ps ∧
      ∀ t, Word.Short (Small r R a) (4*ps.length) (evaluate E r t (Word.eval ls)) := by
  induction ps with
  | nil => exact ⟨[],rfl,fun _ => Word.Short.one _ _⟩
  | cons p ps ih =>
    rw [List.forall_mem_cons] at hp
    obtain ⟨x,hx,hx'⟩ := straight hr ha hp.1.1
    obtain ⟨y,hy,hy'⟩ := straight hr ha hp.1.2
    obtain ⟨ls,he,hs⟩ := ih hp.2
    refine ⟨(x,y) :: ls,?_,?_⟩
    · rw [Word.eval_cons,map_mul,map_commutatorElement,he,Word.eval_cons]
      change ⁅x.val 1,y.val 1⁆ * _ = _
      rw [hx,hy]
    · intro t
      rw [Word.eval_cons,map_mul,map_commutatorElement,List.length_cons]
      have hxy : Word.Short (Small r R a) 4 ⁅evaluate E r t x,evaluate E r t y⁆ :=
        short_comm (hx' t) (hy' t)
      exact (hxy.mul (hs t)).weaken (by omega)

theorem lift_small (hr : 1 ≤ r) {m : ℕ} (p : Paths E r)
    (hp : ∀ t, Small r R (1/2) (p.val t))
    (ha : 0 ≤ a) (hcost : (((4*m : ℕ) : ℝ)+1)*letterCost r*a ≤ 1/2)
    (hw : Word.Both r R a m (p.val 1)) : Lift p := by
  have hL : 1 ≤ (((4*m : ℕ) : ℝ)+1)*letterCost r :=
    one_le_mul_of_one_le_of_one_le (by simp) (letter_one r)
  have ha' : a < 1 := ((le_mul_of_one_le_left ha hL).trans hcost).trans_lt (by norm_num)
  obtain ⟨ps,hl,hb,he⟩ := hw
  obtain ⟨ls,he',hs⟩ := lift_pairs hr ha' ps hb
  refine ⟨ls,relative_small hr (by norm_num : (1:ℝ)/2 < 1) hp ?_ (he'.trans he).symm⟩
  intro t
  have h := hs t
  rw [hl] at h
  exact (small_short ha (hcost.trans (by norm_num)) h).mono le_rfl hcost

end Critical.Component
