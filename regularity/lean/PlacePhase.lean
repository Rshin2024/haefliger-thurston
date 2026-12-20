import PlaceEmbedding

/-!
# Geometric implementation of the three address sweeps

The input address polynomial bounds, separation, count and irrational
lanes are the ones checked by the assembly construction. A common
finite exceptional set suffices to fit every copy of a given array in
every phase. There is no uniform bound on the number of copies.
-/

noncomputable section
namespace HaefligerThurston.Placement
open Rapid Set Real Filter Assembly Assembly.Rates Assembly.Address

variable {S : Type} {I : S → Type} {a : ∀ s, Addresses (I s)} {A : All I → ℝ}
  {L D : S → ℝ}

structure Schedule (a : ∀ s, Addresses (I s)) (A : All I → ℝ) (L D : S → ℝ) : Prop where
  cost : Address.Controlled a A
  lower : ∀ s, 0 ≤ L s
  middle : ∀ s, 0 ≤ D s
  floor : ∀ i : All I, L i.1 ≤ A i
  cap : ∀ i : All I, D i.1 ≤ A i

def phase (h : Schedule a A L D) (R : Phases a) : Plan (Nodes R) S where
  owner := row
  A := weight R A
  L := L
  D := D
  q := location R
  radius i := gap a i.source
  area i := (compression L D).chart (row i) '' R.strip i
  nonneg i := h.cost.positive i.source
  lower := h.lower
  middle := h.middle
  floor i := h.floor i.source
  cap i := h.cap i.source
  growth := (h.cost.multiplicity R).2
  positions := ⟨location_nn R,(h.cost.positions R).smaller (fun _ => le_add_of_nonneg_right
    (by norm_num : (0:ℝ) ≤ 2))⟩
  small i := (gap_small a i.source).trans (by norm_num)
  fit i _ hx := shift_in_strip L D h.middle R i hx
  apart i j e hn := R.chart_disjoint _ (compression L D).one_to_one i j e hn

lemma Schedule.clearance (h : Schedule a A L D) {w : All I → ℝ} (hd : Dominates w A)
    {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ i in cofinite, exp (-w i)*K ≤ gap a i := by
  have u := h.cost.thin (u:=fun i => (2*K)*exp (-w i)) hd (fun _ => by positivity)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hK) (fun _ => le_rfl)
  filter_upwards [u] with i hi
  rw [gap]
  linarith

lemma weaker {J E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w v : J → ℝ} {x : J → Diff E} (h : Decays w x) (e : ∀ᶠ i in cofinite, v i ≤ w i) :
    Decays v x := by
  intro n
  obtain ⟨b,hb,hk⟩ := h n
  exact ⟨b,hb.relax e,hk⟩

variable {F P : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {B : ThinArray.Weight (All I)} {w : ThinArray.Witness B}
  {x : All I → Diff (Space F P)}

theorem Schedule.prepare (h : Schedule a B.val L D) (hx : ThinArray.Over w x) :
    ∃ (K : ℝ) (y : All I → Diff (Space F P)), 1 ≤ K ∧ y =ᶠ[cofinite] x ∧
      ∀ R : Phases a, y ∘ (Copies.source (N:=Phases.len R)) ∈ (phase h R).source F P K := by
  obtain ⟨r,hr,hs⟩ := hx.supports
  let K := max r 1
  let V := {i : All I | exp (-w.val i)*r ≤ gap a i}
  let y := ThinArray.cut V x
  have he : ∀ᶠ i in cofinite, i ∈ V := h.clearance w.faster hr
  have ht := hx.cut V
  have hb : Both B.val y :=
    ⟨weaker ht.decay.1 w.faster.eventually_le,weaker ht.decay.2 w.faster.eventually_le⟩
  refine ⟨K,y,le_max_right ..,he.mono (fun _ hi => ThinArray.cut_mem _ hi),?_⟩
  intro R
  refine ⟨hb.along Copies.source (fun _ => le_rfl),?_⟩
  intro j
  change Fixes (window F P K (gap a j.source)) (ThinArray.cut V x j.source)
  by_cases hj : j.source ∈ V
  · rw [ThinArray.cut_mem _ hj]
    exact ThinArray.fixes_le (hs _) (prod_mono
      (Metric.closedBall_subset_closedBall hj) (Metric.closedBall_subset_closedBall (le_max_left ..)))
  · rw [ThinArray.cut_out _ hj]
    exact fun _ _ => rfl

end HaefligerThurston.Placement
