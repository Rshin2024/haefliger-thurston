import ChainMarks

/-! Stability of the sample estimates under affine restrictions,
including re-normalization and all marked faces. -/
noncomputable section
namespace HaefligerThurston.Localize
open Fourier Fourier.Graph Diagram.Grid Smooth AffinePlot AffinePlot.Sheets Rapid
open Wall Refinement Refinement.Tuples
open scoped Diagram Classical ContDiff
variable {ι I J X Y : Type} [Fintype ι] {n m k a r : ℕ} {c d ε : ℝ}
    {S : Set (Space ι)} {R : Gauge.Rates} {F : Gauge.Plots ι X}
    {g : Point n → Lifts ι} {v : Fin (n+1) → X} {A B : ℕ → ℝ}
    {y : Gauge.Tag ι} {z : Graph.Chains ι}

variable {E V : Set (Graph.Ω ι)}
    {U T : Model ι (Fin (n+1))}

lemma smooth_weaken {p : Point n → Actual ι} (a : Smooth d A p) (hd : 0≤d) (e : d≤c)
    (h : ∀ r, A r ≤ B r) (b : ∀ r,0≤B r) : Smooth c B p := by
  obtain ⟨g,p,u⟩ := a
  exact ⟨g,p,resize_joint (Gauge.Extension.mono u hd h) e b⟩

lemma marked_weaken (a : Marked E d A n z) (v : V ⊆ E) (hd : 0≤d) (e : d≤c)
    (h : ∀ r,A r≤B r) (b : ∀ r,0≤B r) : Marked V c B n z := by
  obtain ⟨F,H,w,rfl⟩ := a
  exact ⟨_,_,⟨smooth_weaken w.left hd e h b,smooth_weaken w.right hd e h b,
    w.same.restrict v⟩,rfl⟩

structure Suitable (d : ℝ) (A : ℕ → ℝ) : Prop where
  positive : 0 ≤ d
  unit : d ≤ 1
  cost : ∀ r, 0 ≤ A r
  base : d*A 1 ≤ 1/2

lemma good_pull (u : Good E d A U T) (e : Suitable d A)
    (f : Fin (m+1) → Fin (n+1)) :
    Good E d (faceCost A m) (U.pull f) (T.pull f) := by
  have y (F : Model ι (Fin (n+1))) :
      sample (F.pull f) id = sample F id ∘ bary (corner ∘ f) :=
    sample_map F id f
  constructor
  · rw [y];exact u.left.pull e.cost e.positive e.unit e.base _
  · rw [y];exact u.right.pull e.cost e.positive e.unit e.base _
  · rw [y,y];exact u.same.pull _

lemma mark_chain (U T : Model ι X) (x : Normal X) :
    Diagram.face _ (mark (Graph.act ι) U T x) = mark (Graph.act ι) U T (Refinement.Tuples.d X x) := by
  rw [mark,AddMonoidHom.sub_apply,map_sub,Diagram.face_trace,Diagram.face_trace];rfl

lemma down (u : Marked E d A (n+1) z) (e : Suitable d A) :
    Terms (Marked E d (faceCost A n) n) (n+2) (Diagram.face _ z) := by
  obtain ⟨F,H,w,rfl⟩ := u
  rw [mark_chain,simplex,d_q,boundary_word]
  have h := Diagram.Grid.faces_width (Graph.whole (n+1))
  have t : (Graph.whole (n+1)).length=n+2 := List.length_ofFn
  rw [t] at h
  apply counted h ((mark (Graph.act ι) F H).comp (q _))
  intro l hl
  have s := hl.length
  rw [t] at s
  obtain ⟨f,rfl⟩ := Gauge.list_of_length (Nat.succ.inj s)
  exact ⟨_,_,good_pull w e f,(mark_pull f).symm⟩

end HaefligerThurston.Localize
