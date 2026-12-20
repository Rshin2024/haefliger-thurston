import PathsLaunch
import PathsPosColumns

/-!
# Simultaneous kernels of sheet restrictions

A mask names all colors forgotten by one restriction. A larger
overwrite factors through the retained colors on every input whose
colors share an exterior germ. We use the natural unnormalized
section before applying this factorization.
-/

noncomputable section
namespace HaefligerThurston.Paths.Joint
open Fourier Fourier.Graph Fourier.Graph.Color Sheets
open Refinement Refinement.Tuples
open scoped Diagram Classical

variable {ι : Type} [Fintype ι] {n m : ℕ} {A : ℕ → ℝ} {d : ℝ} {E : Set (Graph.Ω ι)}
  {y : Bundle ι} {L : List ι} {o : Option ι} {u : Set ι → Prop}

def mask : Option ι → Set ι → Prop
  | none => fun s => s=∅
  | some i => fun s => i ∈ s

abbrev Kept (o : Option ι) := {s : Set ι // ¬ mask o s}

instance inhabited [Nonempty ι] (o : Option ι) : Nonempty (Kept o) := by
  cases o with
  | none => exact ⟨⟨Set.univ,Set.univ_nonempty.ne_empty⟩⟩
  | some i => exact ⟨⟨∅,by exact Set.notMem_empty _⟩⟩

def names (L : List ι) : List (Option ι) := none :: L.toFinset.toList.map some

lemma names_length (L : List ι) : (names L).length ≤ Fintype.card ι + 1 := by
  rw [names,List.length_cons,List.length_map,Finset.length_toList]
  exact Nat.succ_le_succ (Finset.card_le_univ _)

def test (o : Option ι) := restrictTo ι (Subtype.val : Kept o → Set ι)

lemma all_tests : memberOf L y ↔ ∀ o ∈ names L, test o y = 0 := by
  constructor
  · intro h o
    cases o with
    | none => exact fun _ => h.1
    | some i =>
      intro m
      exact h.2 i (by simpa [names] using m)
  exact fun h => ⟨h none (by simp [names]),fun i hi => h (some i) (by simp [names,hi])⟩

def fromRetained (E : Set (Graph.Ω ι)) (d : ℝ) (A : ℕ → ℝ) (u : Set ι → Prop)
    (j : Kept o) (F : Palette ι (Kept o) (Fin (n+1))) :=
  combine fun s : Set ι =>
    if u s then reference E d A (get F j)
    else if h : ¬ mask o s then get F ⟨s,h⟩ else get F j

lemma read_replacement {F : Paint ι n} (g : Color.Good E d A F) (b : ∀ s, mask o s → u s)
    (j : Kept o) :
    replace E d A u ∅ F =
      fromRetained E d A u j (Color.restrict F (Subtype.val : Kept o → Set ι)) := by
  apply Sheets.ext
  intro s
  rw [replaced,fromRetained,get_combine]
  by_cases v : u s
  · rw [ite_eq_left v,ite_eq_left v]
    exact reference_eq (f:=get F ∅) (g:=get F j.val) (g.same _ _)
  rw [ite_eq_right v,ite_eq_right v,dite_eq_left (mt (b s) v)];rfl

abbrev RawPaint (ι : Type) [Fintype ι] := FreeAbelianGroup (Color.Source ι (Set ι))

def after (E : Set (Graph.Ω ι)) (d : ℝ) (A : ℕ → ℝ) (u : Set ι → Prop)
    (j : Kept o) : FreeAbelianGroup (Color.Source ι (Kept o)) →+ Bundle ι :=
  FreeAbelianGroup.lift fun t => Color.realize (fromRetained E d A u j t.2)

lemma overwrite_eq {x : RawPaint ι} (g : Terms (Color.Source.member E d A n) m x)
    (b : ∀ s, mask o s → u s) (j : Kept o) :
    overwrite E d A u ∅ x = after E d A u j
      (FreeAbelianGroup.map (Color.Source.keep (Subtype.val : Kept o → Set ι)) x) := by
  let a := overwrite E d A u ∅
  let c := (after E d A u j).comp
    (FreeAbelianGroup.map (Color.Source.keep (Subtype.val : Kept o → Set ι)))
  apply sub_eq_zero.mp
  change (a-c) x = 0
  apply AddMonoidHom.mem_ker.mp
  apply g.mem
  rintro _ ⟨F,w,_,rfl⟩
  apply AddMonoidHom.mem_ker.mpr
  rw [AddMonoidHom.sub_apply,sub_eq_zero]
  dsimp only [a,c]
  rw [AddMonoidHom.comp_apply,overwrite_one,read_replacement w b j,
    FreeAbelianGroup.map,FreeAbelianGroup.lift_apply_of,Function.comp_apply,after,FreeAbelianGroup.lift_apply_of]
  rfl

lemma overwrite_zero [Nonempty ι] (g : Terms (Color.Source.member E d A n) m
    (Color.Source.unpack ι _ y)) (e : y ∈ Diagram.Grid.genuine (base ι (Set ι)))
    (b : ∀ s, mask o s → u s) (h : test o y=0) :
    overwrite E d A u ∅ (Color.Source.unpack ι _ y) = 0 := by
  rw [overwrite_eq g b (Classical.arbitrary (Kept o)),
    Color.Source.keep_zero e (Subtype.val : Kept o → Set ι) h,map_zero]

end HaefligerThurston.Paths.Joint
