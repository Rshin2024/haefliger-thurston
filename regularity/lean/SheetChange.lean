import SheetProjection

/-! Successively erase every label hit by a prescribed set of
coordinates. A successive difference is supported in a new kernel. -/
noncomputable section
namespace HaefligerThurston.Sheets
open Smooth Fourier Fourier.Graph Fourier.Graph.Color
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι κ Λ X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A : ℕ → ℝ} {d : ℝ} {E : Set (Graph.Ω ι)}
    {F H : Palette ι κ (Fin (n+1))}
    {z : Cycle ι κ}
open Color.Source
variable {y : Bundle ι} {f h : Paint ι n}


def hit (l : List ι) (s : Set ι) := ∃ i∈l, i∈s

def change (E : Set (Graph.Ω ι)) (d : ℝ) (A : ℕ → ℝ) (l : List ι) : Bundle ι →+ Bundle ι :=
  (overwrite E d A (hit l) ∅).comp (Source.unpack ι _)

lemma change_val (l : List ι) (y : Bundle ι) :
    change E d A l y = overwrite E d A (hit l) ∅ (Source.unpack ι _ y) := rfl

lemma change_empty (e : y ∈ Diagram.Grid.genuine (base ι (Set ι))) :
    change E d A [] y = y := by
  have a : hit ([] : List ι) = fun _ => False := by funext x; simp [hit]
  rw [change_val,a]
  have b : overwrite E d A (fun _ : Set ι => False) ∅ = pack ι (Set ι) := by
    apply FreeAbelianGroup.lift_ext
    intro s
    obtain ⟨n,f⟩ := s
    rw [overwrite_one,untouched,pack_of]
  rw [b,Source.restored e]

lemma same_new (i : ι) (l : List ι) (y : Bundle ι) :
    zeroSheet i (change E d A l y) = zeroSheet i (change E d A (i::l) y) := by
  apply restrict_same
  intro s
  dsimp only [hit,inside]
  simp [s.property]

lemma origin_change (l : List ι) (e : y ∈ Diagram.Grid.genuine (base ι (Set ι))) :
    origin ι (change E d A l y) = origin ι y := by
  have h : restrictTo ι (fun _ : Unit => ∅) (change E d A l y) =
      restrictTo ι (fun _ : Unit => ∅) (change E d A [] y) := by
    apply restrict_same
    intro j
    simp [hit]
  rw [change_empty e,single_color,single_color] at h
  have u := congrArg (Diagram.each (Graph.act ι) ()).pass h
  rwa [projects,projects] at u

def embedOne (E : Set (Graph.Ω ι)) (d : ℝ) (A : ℕ → ℝ) (a : Color.Source ι Unit) :=
  realize (combine fun S : Set ι =>
    if S = ∅ then get a.2 () else reference E d A (get a.2 ()))

lemma complete (l : List ι) (a : ∀ i, i ∈ l)
    (u : Color.Source ι (Set ι)) :
    realize (replace E d A (hit l) ∅ u.2) =
      embedOne E d A (keep (fun _ : Unit => ∅) u) := by
  dsimp only [keep,embedOne]
  apply congrArg realize
  apply ext
  intro S
  rw [replaced]
  by_cases e : S=∅
  · subst S;simp only [hit,Set.notMem_empty,exists_false,and_false,ite_false,
      get_combine,ite_true];rfl
  obtain ⟨i,hi⟩ := Set.nonempty_iff_ne_empty.mpr e
  rw [ite_eq_left (show hit l S from ⟨i,a i,hi⟩),get_combine,ite_eq_right e]
  rfl

theorem last_zero (l : List ι) (a : ∀ i, i ∈ l)
    (e : y ∈ Diagram.Grid.genuine (base ι (Set ι))) (t : origin ι y=0) :
    change E d A l y = 0 := by
  have b : restrictTo ι (fun _ : Unit => ∅) y = 0 := by rw [single_color,t,map_zero]
  exact Source.forget_zero e (fun _ : Unit => ∅) b _ (embedOne E d A) (complete l a)

end HaefligerThurston.Sheets
