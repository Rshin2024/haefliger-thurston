import RapidCell

/-! The admissible grids form a subgroup closed under arbitrary masks,
extraction, and the three index changes. -/
noncomputable section
namespace HaefligerThurston.Rapid
open HaefligerThurston.Summation HaefligerThurston.Slots
open Filter Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def entries (x : Grid (Diff E)) (z : Cell) := read x z.1 z.2

def arrays (D : Set E) : Subgroup (Grid (Diff E)) where
  carrier := {x | Both clock (entries x) ∧ ∀ z, Fixes D (entries x z)}
  one_mem' := ⟨Both.one clock,fun _ _ _ => rfl⟩
  mul_mem' := by
    rintro u v ⟨h,hu⟩ ⟨k,hv⟩
    exact ⟨h.mul k clock_nn,fun z => (hu z).mul (hv z)⟩
  inv_mem' := by
    rintro u ⟨h,hu⟩
    exact ⟨h.inv,fun z => (hu z).inv⟩

variable {D D' : Set E} {x y : Grid (Diff E)}

lemma arrays_iff : x ∈ arrays D ↔ Both clock (entries x) ∧ ∀ z, Fixes D (entries x z) := Iff.rfl

lemma arrays_mono (h : D ⊆ D') : arrays D ≤ arrays D' := by
  rintro u ⟨hx,hu⟩
  exact ⟨hx,fun i p hp => hu i p (fun a => hp (h a))⟩

lemma relocate_decays {x y : Cell → Diff E} (h : Decays clock x) (f : Cell → Cell)
    (hf : ∀ z, number z ≤ number (f z)+1) (e : ∀ z, y z = 1 ∨ y z = x (f z)) :
    Decays clock y := by
  intro n
  obtain ⟨a,ha,hx⟩ := h n
  refine ⟨_,transfer ha f hf,fun z => ?_⟩
  rcases e z with q | q
  · rw [q]
    exact (Size.one n).mono le_rfl (hx (f z)).nonneg
  · rw [q]; exact hx _

lemma arrays_relocate (h : x ∈ arrays D)
    (e : ∀ z, entries y z = 1 ∨ ∃ i, number z ≤ number i + 1 ∧ entries y z = entries x i) :
    y ∈ arrays D := by
  have ee (z : Cell) : ∃ i, number z ≤ number i + 1 ∧
      (entries y z = 1 ∨ entries y z = entries x i) := by
    rcases e z with q | ⟨i,hi,q⟩
    · exact ⟨z,by omega,.inl q⟩
    · exact ⟨i,hi,.inr q⟩
  choose f hf he using ee
  obtain ⟨⟨a,b⟩,u⟩ := arrays_iff.mp h
  refine ⟨⟨relocate_decays a f hf he,relocate_decays b f hf ?_⟩,?_⟩
  · intro z
    rcases he z with eq|eq
    · exact .inl (by simp [eq])
    · exact .inr (congrArg Inv.inv eq)
  · intro z
    rcases he z with eq|eq
    · rw [eq];exact fun _ _ => rfl
    · rw [eq];exact u _

lemma mask_mem (h : x ∈ arrays D) (m : Cut) : mask m x ∈ arrays D := by
  apply arrays_relocate h
  intro z
  simp only [entries,Slots.read,mask]
  split
  · exact .inr ⟨z,by omega,rfl⟩
  · exact .inl rfl

lemma pick_mem (h : x ∈ arrays D) (s : Start) (k : ℕ) : pick s k x ∈ arrays D := by
  apply arrays_relocate h
  rintro ⟨ν,r,j⟩
  simp only [entries,Slots.read,pick]
  split
  · refine .inr ⟨(ν,r,s (ν,r)+k),?_,rfl⟩
    simp only [number];omega
  · exact .inl rfl

lemma col_mem (h : x ∈ arrays D) : colUp x ∈ arrays D := by
  apply arrays_relocate h
  rintro ⟨ν,r,_|j⟩
  · exact .inl rfl
  · exact .inr ⟨(ν,r,j),le_rfl,rfl⟩

lemma up_mem (h : x ∈ arrays D) : rowUp x ∈ arrays D := by
  apply arrays_relocate h
  rintro ⟨ν,_|r,j⟩
  · exact .inl rfl
  · exact .inr ⟨(ν,r,j),by simp only [number];omega,rfl⟩

lemma down_mem (h : x ∈ arrays D) : rowDown x ∈ arrays D := by
  apply arrays_relocate h
  rintro ⟨ν,r,j⟩
  exact .inr ⟨(ν,r+1,j),by simp only [number];omega,rfl⟩

end HaefligerThurston.Rapid
