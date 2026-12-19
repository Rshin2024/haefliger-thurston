import ChainThreshold

/-! Control of protected collars indexed by coordinates and cuts.
The displacements add linearly, independently of multiplicity. -/
noncomputable section
namespace HaefligerThurston.Localize
open Fourier Fourier.Graph Diagram.Grid Smooth AffinePlot AffinePlot.Sheets Rapid
open Wall Refinement Refinement.Tuples
open scoped Diagram Classical ContDiff
variable {ι I J X Y : Type} [Fintype ι] {n m k a r : ℕ} {c d ε : ℝ}
    {S : Set (Space ι)} {R : Gauge.Rates} {F : Gauge.Plots ι X}
    {g : Point n → Lifts ι} {v : Fin (n+1) → X} {A B : ℕ → ℝ}
    {y : Gauge.Tag ι} {z : Graph.Chains ι}

variable {p t j q : ℕ}
open scoped BigOperators


abbrev Markers (ι : Type) (p : ℕ) := Set (ι × Cuts p)

def margin (p : ℕ) (ε : ℝ) (k : ℕ) := band p - (k:ℝ) * ε

def protect (V : Markers ι p) (ε : ℝ) (k : ℕ) :=
  {x | ∃ i ∈ V, x ∈ collarAt i.1 (center p i.2) (margin p ε k)}

def assign (i : ι) (l : List (Cuts p)) : Markers ι p :=
  {z | z.1=i ∧ z.2 ∈ l}

omit [Fintype ι] in
lemma collar_mono {i : ι} {u r s : ℝ} (e : r ≤ s) :
    collarAt i u r ⊆ collarAt i u s := by
  rintro _ ⟨t,h,a⟩
  exact ⟨t,h,a.trans e⟩

lemma margin_down (he : 0≤ε) (t : k≤m) : margin p ε m ≤ margin p ε k :=
  sub_le_sub_left (mul_le_mul_of_nonneg_right (by exact_mod_cast t) he) _

omit [Fintype ι] in
lemma protect_mono {V U : Markers ι p} (e : 0≤ε) (w : V ⊆ U) (t : k≤m) :
    protect V ε m ⊆ protect U ε k := by
  rintro x ⟨i,h,a⟩
  exact ⟨i,w h,collar_mono (margin_down e t) a⟩

lemma spend {V U : Markers ι p} (w : V ⊆ U) :
    Allows ε (protect U ε k) (protect V ε (k+1)) := by
  rintro g a x ⟨i,h,f⟩
  refine ⟨i,w h,?_⟩
  have u := move_collar a f
  rwa [show margin p ε (k+1) + ε = margin p ε k by
    unfold margin; push_cast;ring] at u

lemma add_cut (V : Markers ι p) (i : ι) (b : Cuts p) (l : List (Cuts p)) (e : 0≤ε) :
    protect (V ∪ assign i (b::l)) ε (k+1) ⊆
      protect (V ∪ assign i l) ε k ∪ ((spaced p).selectors i).region b := by
  rintro x ⟨q,h,v⟩
  rcases h with h|⟨a,h⟩
  · exact Or.inl (protect_mono e Set.Subset.rfl (Nat.le_succ _) ⟨q,Or.inl h,v⟩)
  rcases List.mem_cons.mp h with b'|t
  · rw [a,b'] at v
    exact Or.inr (collar_mono (show margin p ε (k+1)≤band p from
      sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) e)) v)
  · exact Or.inl (protect_mono e Set.Subset.rfl (Nat.le_succ _) ⟨q,Or.inr ⟨a,t⟩,v⟩)

def tolerance (p t : ℕ) := band p / (2*((t:ℝ)+1))

lemma tolerance_pos (p t : ℕ) : 0 < tolerance p t :=
  div_pos (spaced p).pos (by positivity)

lemma margin_ge (a : k≤t) : band p / 2 ≤ margin p (tolerance p t) k := by
  have h := (spaced p).pos
  have g : (k:ℝ) ≤ (t:ℝ)+1 :=
    (Nat.cast_le.mpr a).trans (le_add_of_nonneg_right zero_le_one)
  rw [margin,tolerance,←mul_div_assoc]
  field_simp
  nlinarith

end HaefligerThurston.Localize
