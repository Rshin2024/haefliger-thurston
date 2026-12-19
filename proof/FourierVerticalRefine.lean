import FourierVerticalOffer
/-!
# Recovering the required collar slack while preserving every physical cut
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

open Graph
variable {D : ℕ} {σ τ : Localize.Label ι D}

def finer (D k : ℕ) := D+(D+3)*k

lemma count_finer (D k : ℕ) : count (finer D k)=count D*(k+1) := by
  unfold count finer;ring

def raised (k : ℕ) (j : Cuts D) : Cuts (finer D k) :=
  ⟨j.val*(k+1),by rw [count_finer];exact Nat.mul_lt_mul_of_pos_right j.isLt (Nat.succ_pos _)⟩

lemma center_raised (k : ℕ) (j : Cuts D) : Graph.center (finer D k) (raised k j)=Graph.center D j := by
  unfold Graph.center raised
  dsimp only
  rw [count_finer,Nat.cast_mul,Nat.cast_mul,←neg_mul]
  have e : (0:ℝ)<(k+1:ℕ) := by positivity
  field_simp

lemma band_finer (D k : ℕ) : band (finer D k)=band D/((k:ℝ)+1) := by
  rw [Graph.band,Graph.band,count_finer,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

lemma width_finer (D k : ℕ) :
    Slot.Boxes.width (finer D k)=Slot.Boxes.width D/((k:ℝ)+1) := by
  rw [Slot.Boxes.width,Slot.Boxes.width,band_finer,div_right_comm]

lemma width_gain {k l : ℕ} (h : k<l) (e : l≤D+1) :
    allowance D ≤ Slot.Boxes.width (finer D k)-Slot.Boxes.width (finer D l) := by
  rw [allowance,width_finer,width_finer]
  have c : (k:ℝ)+1≤l := by exact_mod_cast h
  have v : (l:ℝ)≤D+1 := by exact_mod_cast e
  have w := Slot.Boxes.width_pos D
  have a : ((k:ℝ)+1)*(l+1)≤((D:ℝ)+2)^2 := by
    rw [sq];exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have g : (Slot.Boxes.width D) / ((D:ℝ)+2)^2 ≤
      (Slot.Boxes.width D)/(((k:ℝ)+1)*(l+1)) :=
    div_le_div_of_nonneg_left w.le (by positivity) a
  apply g.trans
  field_simp
  linarith

def retag (σ : Localize.Label ι D) (k : ℕ) : Localize.Label ι (finer D k) where
  active := σ.active
  axes := σ.axes
  reserved := σ.reserved
  walls := (fun z : ι × Cuts D => (z.1,raised k z.2)) '' σ.walls
  first i := raised k (σ.first i)

omit [Fintype ι] in
lemma retag_first (σ : Localize.Label ι D) (k : ℕ) :
    Graph.Color.first (retag σ k)=Graph.Color.first σ := funext (fun _ => center_raised k _)

omit [Fintype ι] in
lemma retag_covers (h : σ.Protected Set.univ) (k : ℕ) :
    (retag σ k).Protected Set.univ := fun i e => ⟨(i,σ.first i),h i e,rfl⟩

omit [Fintype ι] in
lemma retag_wall {j : ι} {k : ℕ} {l : Cuts (finer D k)} (h : (j,l)∈(retag σ k).walls) :
    ∃ m, (j,m)∈σ.walls ∧ Graph.center (finer D k) l=Graph.center D m := by
  obtain ⟨⟨i,m⟩,e,b⟩ := h
  change (i,raised k m)=(j,l) at b
  cases b
  exact ⟨m,e,center_raised _ _⟩


end HaefligerThurston.Fourier.Vertical
