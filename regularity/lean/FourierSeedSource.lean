import FourierSeedBase
/-!
# The actual source simplices and the chosen lifts agree
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Seed
open Finsupp hiding some
open Wall Wall.Tuples.Tensor Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Paired
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open scoped Classical
variable {ι : Type} [Fintype ι] {k n d p m r L : ℕ}
    {U : Set (Lifts ι)} {x : Normal (Actual ι)} {y : Col Unit (Actual ι)}
    {T δ : ℝ}

lemma centered.pure (U : Set (Lifts ι)) (d : ℕ) : Bridge.pure (centered U d) :=
  fun _ ⟨_,_,_,_,e⟩ => ⟨(),_,e⟩

lemma plain (hd : 0<d) (w : Terms (centered U d) m y) :
    Terms (Round.Plain (Set.univ : Set Unit) (fun _ => 0) d d) m y := by
  apply w.relax
  rintro _ ⟨v,hv,hl,_,rfl⟩
  exact ⟨(),trivial,_,hd,by rw [List.length_map,hv,zero_add],by rw [List.length_map,hv];omega,
    by rw [last_hom,hl,map_one],fun _ _ _ _ => trivial,rfl⟩

lemma lifts {v : List (Lifts ι)} (hv : v.length=d+1) (hl : last v=1)
    (p : Prelim.Ratios U v) (u : ∀ f∈U, torusGauge f 1 ≤ 1/4)
    {a : Actual ι} (e : a∈v.map (torus ι).ρ) :
    Mix.pick a∈v ∧ Mix.pick a∈U ∧ (torus ι).ρ (Mix.pick a)=a := by
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp e
  have hw := last_mem v (List.ne_nil_of_length_pos (by omega))
  rw [hl] at hw
  have hu := p g hg _ hw
  rw [inv_one,mul_one] at hu
  have hs : SmallLift g := fun x => ((Tame.size _ 1 x).value).trans (u g hu)
  rw [Mix.pick,(torus ι).selected_eq hs rfl]
  exact ⟨hg,hu,rfl⟩

lemma represented (w : Terms (centered U d) m y) (u : ∀ f∈U, torusGauge f 1 ≤ 1/4)
    {q : Pin Unit (Actual ι)} (hq : q∈(pack y).support) {a : Actual ι} (e : a∈q.2.val) :
    (torus ι).ρ (Mix.pick a)=a ∧ Mix.pick a∈U ∧ ∀ b∈q.2.val, Mix.quotient a b∈U := by
  obtain ⟨v,hv,hl,p,qv⟩ := term_at (centered.pure _ _) w hq
  have ht := (recognized qv).2
  rw [ht] at e ⊢
  obtain ⟨ax,ay,az⟩ := lifts hv hl p u e
  exact ⟨az,ay,fun _ hb => p _ ax _ (lifts hv hl p u hb).1⟩

lemma captured (w : Terms (centered U d) m y) (u : ∀ f∈U, torusGauge f 1 ≤ 1/4) :
    Age.entries y ∪ Age.ratios y ⊆ U := by
  rintro _ (⟨t,ht,a,ha,rfl⟩|⟨t,ht,a,ha,b,hb,rfl⟩)
  · exact (represented w u ht ha).2.1
  · exact (represented w u ht ha).2.2 _ hb

def frame (y : Col Unit (Actual ι)) (m : ℕ) : Round.Frame ι where
  index := Unit
  h _ := 0
  X := matrix _
  mark := root _
  kept := {()}
  axes _ := ∅
  age := 0
  grades := Age.start _
  history _ := ∅
  chain := y
  localWidth := 0
  width := m+1

lemma empty_pin (i : Unit) (t : Pin Unit (Actual ι))
    (e : t∈(pack ((matrix (Actual ι)).row i)).support) : False := by
  change t ∈ (pack (0:Col Unit (Actual ι))).support at e
  rw [map_zero,support_zero] at e
  exact Finset.notMem_empty _ e

lemma no_actors (y : Col Unit (Actual ι)) (m : ℕ) :
    (frame y m).actors = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro f ⟨i,_,t,e,_⟩
  exact empty_pin i t e

lemma no_rel (y : Col Unit (Actual ι)) (m : ℕ) :
    Round.relative (frame y m).X (↑(frame y m).kept) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro f ⟨i,_,t,e,_⟩
  exact empty_pin i t e

lemma small (y : Col Unit (Actual ι)) (m : ℕ) :
    (frame y m).small = Age.entries y ∪ Age.ratios y := by
  rw [Round.Frame.small,no_rel,Set.empty_union]
  rfl

end HaefligerThurston.Fourier.Tower.Seed
