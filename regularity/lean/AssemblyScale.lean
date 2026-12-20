import AssemblyAddress
import AssemblyCounts

/-!
# Cost, clearance and multiplicity for the three sweeps

The addresses are allowed to be unbounded at any fixed outer index.
Use the same weight on every copy of a slot. The inverse clearance,
the number of copies, and the address size are all exponential in this
weight. The support fails to fit at only finitely many original labels.
-/

namespace HaefligerThurston.Assembly
noncomputable section
open Real Filter

namespace Rates

variable {I : Type} {A u w r : I → ℝ}

lemma Proper.diverge (h : Proper A) : Tendsto A cofinite atTop := by
  apply tendsto_atTop.mpr
  intro b
  exact eventually_cofinite.mpr ((h b).subset fun i hi => (lt_of_not_ge hi).le)

lemma Rapid.eventually_small (h : Rapid A u) (a : Proper A) : ∀ᶠ i in cofinite, u i < 1 := by
  obtain ⟨C,_,b⟩ := h 1 zero_lt_one
  filter_upwards [(tendsto_exp_atTop.comp a.diverge).eventually (eventually_gt_atTop C)] with i hi
  apply lt_of_le_of_lt (b i)
  rw [neg_one_mul,exp_neg,← div_eq_mul_inv,div_lt_one (exp_pos _)]
  exact hi

lemma Rapid.fits (h : Rapid A u) (a : Proper A) (pos : ∀ i, 0 ≤ u i)
    (p : ∀ i, 0 < r i) (cost : Cost A (fun i => 1/r i)) :
    ∀ᶠ i in cofinite, u i < r i := by
  obtain ⟨c,d,hc,hd,b⟩ := cost
  have v : Rapid A (fun i => u i / r i) := by
    apply h.cost hc hd
    intro i
    rw [div_eq_mul_one_div,mul_comm]
    exact mul_le_mul_of_nonneg_right (b i) (pos _)
  filter_upwards [v.eventually_small a] with i hi
  exact (div_lt_one (p i)).mp hi

def Dominates (w A : I → ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∀ᶠ i in cofinite, M*A i ≤ w i

lemma Dominates.rapid (h : Dominates w A) {c : ℝ} (hc : 0 ≤ c)
    (b : ∀ i, u i ≤ c * exp (-w i)) : Rapid A u := by
  intro M hm
  apply eventual hc
  filter_upwards [h M hm] with i hi
  exact (b i).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hc)

end Rates

namespace Address

open Rates

def radius (q : ℕ) := clearance q / 3

lemma radius_pos (q : ℕ) : 0 < radius q := div_pos (clearance_pos _) (by norm_num)

lemma radius_bound (q : ℕ) :
    1/radius q ≤ 15*(10*(budget q : ℝ)*budget q+1) := by
  rw [div_le_iff₀ (radius_pos _),radius]
  have h := (div_le_iff₀ (by positivity : (0:ℝ) < 5*(10*(budget q:ℝ)*budget q+1))).mp
    (clearance_bound q)
  linarith

variable {S : Type} {I : S → Type} {a : ∀ s, Addresses (I s)} {A : All I → ℝ}

def address (a : ∀ s, Addresses (I s)) (i : All I) := (a i.1).old i.2

def destination (a : ∀ s, Addresses (I s)) (i : All I) := (a i.1).new i.2

structure Controlled (a : ∀ s, Addresses (I s)) (A : All I → ℝ) : Prop where
  positive : ∀ i, 0 ≤ A i
  proper : Proper A
  growth : Growth Sigma.fst A
  fixed : Cost A (fun i => (address a i : ℝ)+2)
  moved : Cost A (fun i => (destination a i : ℝ)+2)

namespace Controlled

variable (h : Controlled a A)

include h in
lemma square : Cost A (fun i => 10*(budget (address a i) : ℝ)*budget (address a i)) := by
  have p : Cost A (fun i => (budget (address a i) : ℝ)) := by
    have e := h.fixed.smaller (v := fun i => (address a i : ℝ) + 1) (fun i => by linarith)
    have u := ((Cost.constant A 3 (by norm_num)).mul e (fun _ => by positivity)).mul h.fixed
      (fun _ => by positivity)
    simpa [budget] using u
  exact ((Cost.constant A 10 (by norm_num)).mul p (fun _ => by positivity)).mul p
    (fun _ => by positivity)

include h in
lemma radius_cost : Cost A (fun i => 1 / radius (address a i)) := by
  have e := h.square.add (Cost.constant A 1 zero_le_one) h.positive
  exact ((Cost.constant A 15 (by norm_num)).mul e (fun _ => by positivity)).smaller
    (fun _ => radius_bound _)

include h in
theorem thin {u w : All I → ℝ} (d : Dominates w A) (pos : ∀ i, 0 ≤ u i)
    {C : ℝ} (hc : 0 ≤ C) (b : ∀ i, u i ≤ C * exp (-w i)) :
    ∀ᶠ i in cofinite, u i < radius (address a i) :=
  (d.rapid hc b).fits h.proper pos (fun _ => radius_pos _) h.radius_cost

variable (R : Phases a)

include h in
lemma length : Cost A (fun i => (Phases.len R i : ℝ)) := by
  apply ((h.square.add h.fixed h.positive).add h.moved h.positive).smaller
  intro i
  have e : (Phases.len R i : ℝ) ≤ 10*(budget (address a i) : ℝ)*budget (address a i)
      + address a i + destination a i := by
    exact_mod_cast (R i.1).length i.2
  linarith

include h in
theorem multiplicity :
    Proper (A ∘ (Copies.source (N := Phases.len R))) ∧
    Growth (Sigma.fst ∘ (Copies.source (N := Phases.len R))) (A ∘ Copies.source) :=
  ⟨Copies.proper h.proper,Copies.growth h.growth h.positive (h.length R)⟩

include h in
lemma positions :
    Cost (A ∘ (Copies.source (N := Phases.len R))) (fun v =>
      Phases.pos R v.source v.val.2 + 2) := by
  apply ((h.fixed.add h.moved h.positive).copy Copies.source).smaller
  intro u
  have b : Phases.pos R u.source u.val.2 ≤ (address a u.source : ℝ) +
      destination a u.source + 2 := (R _).bounded _ _ u.property |>.2
  dsimp only [Function.comp_apply]
  linarith

end Controlled

namespace Phases

variable (R : Phases a)

def strip (u : Copies (len R)) : Set ℝ :=
  {x | |x - pos R u.source u.val.2| < radius (address a u.source)}

theorem disjoint (u v : Copies (len R)) (outer : u.source.1 = v.source.1) (ne : u ≠ v) :
    Disjoint (strip R u) (strip R v) := by
  rcases u with ⟨⟨⟨s,i⟩,j⟩,hj⟩
  rcases v with ⟨⟨⟨t,k⟩,l⟩,hl⟩
  change s = t at outer
  subst t
  have distinct : (i,j) ≠ (k,l) := by
    intro q
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj q
    exact ne rfl
  have x := (R s).spaced i k j l hj hl distinct
  have y := (R s).spaced k i l j hl hj distinct.symm
  rw [abs_sub_comm] at y
  apply Set.disjoint_left.mpr
  intro u hu hv
  change |u - (R s).pos i j| < clearance ((a s).old i) / 3 at hu
  change |u - (R s).pos k l| < clearance ((a s).old k) / 3 at hv
  rw [abs_sub_comm] at hu
  linarith [abs_sub_le ((R s).pos i j) u ((R s).pos k l),clearance_pos ((a s).old i)]

theorem chart_disjoint {T : Type} (c : S → ℝ → T) (hc : ∀ s, Function.Injective (c s))
    (u v : Copies (len R)) (outer : u.source.1 = v.source.1) (ne : u ≠ v) :
    Disjoint (c u.source.1 '' strip R u) (c v.source.1 '' strip R v) := by
  rw [outer]
  exact Set.disjoint_image_of_injective (hc _) (disjoint R _ _ outer ne)

end Phases
end Address

end
end HaefligerThurston.Assembly
