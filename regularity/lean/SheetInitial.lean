import SheetPaint

/-! The degreewise section of the distinguished projection on
uncolored marked terms. -/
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

variable {D : Gate ι p t} {V : Markers ι p} {l : List ι}

open Diagram.Grid

lemma after_pull (a : Same E (plots f ∅) (plots h ∅)) (v : Fin (m+1) → Fin (n+1)) :
    equalOn E (get (Source.center (f.pull v)) ∅) (get (Source.center (h.pull v)) ∅) := by
  have b : Same E (plots (f.pull v) ∅) (plots (h.pull v) ∅) := by
    rw [plots_pull,plots_pull]
    exact a.pull _
  exact b.right _ _

lemma pair_outside (a : Same E (plots f ∅) (plots h ∅)) :
    forget ι (change E d A (Localize.coordinates ι) (difference f h)) = 0 := by
  let C := overwrite E d A (hit (Localize.coordinates ι)) ∅
  rw [change_val,difference_eq,map_sub,realize,realize,unpack_trace,unpack_trace]
  let T := (forget ι).comp (C.comp (view f-view h))
  have e : T (raw _ (simplex (Graph.whole n))) ∈ (⊥ : AddSubgroup _) := by
    apply of_occurrences (raw_width (show (Graph.whole n).length=n+1 from List.length_ofFn))
    intro l hl
    obtain ⟨v,rfl⟩ := Gauge.list_of_length (show l.length=n+1 from hl)
    dsimp only [T,C]
    rw [AddSubgroup.mem_bot,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
      AddMonoidHom.sub_apply,view_word,view_word,Diagram.vector,Diagram.vector,Source.atom,
      Source.atom,map_sub,overwrite_one,overwrite_one,map_sub,sub_eq_zero]
    exact no_outside (by simp [Localize.coordinates]) (after_pull a v)
  exact AddSubgroup.mem_bot.mp e

def lift (D : Gate ι p t) (k j : ℕ) (V : Markers ι p) :=
  (change (protect V (tolerance p t) k) (D.bound j k) (D.high k)
    (Localize.coordinates ι)).comp (diagonal ι (Set ι))

variable {u : Graph.Chains ι}

lemma lift_origin (a : D.good k j V n u) (s : ℕ) : origin ι (lift D s j V u) = u := by
  have h := Color.Marked.genuine (paint_marked a)
  rw [lift,AddMonoidHom.comp_apply,origin_change _ h,origin,projects]

lemma lift_zero (a : D.good k j V n u) (s : k≤r) : forget ι (lift D r j V u) = 0 := by
  obtain ⟨f,h,w,e⟩ := paint_marked a
  rw [lift,AddMonoidHom.comp_apply,e]
  exact pair_outside ((w.close ∅).restrict
    (protect_mono (tolerance_pos ..).le Set.Subset.rfl s))

lemma lift_cost (a : D.good k j V n u) (s : k<t) (e : n ≤ p+2) :
    Terms (Eligible D (k+1) j V n) (2*2^n) (lift D (k+1) j V u) :=
  cost (Color.unpack (paint_terms a) s e) _ _

end HaefligerThurston.Sheets
