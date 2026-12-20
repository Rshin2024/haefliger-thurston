import Range.RShuffleDefs

/-! Naturality in the source, target, and parameter simplex, including
the comparison with a fixed chart when the parameter degree is zero. -/
noncomputable section
namespace HTRange.R.Shuffler
open FiniteOrderTools FiniteOrderTools.Placement.Linear
open Refinement Model Pairing

variable {D D' L L' : Model} {k l m : ℕ} (S : Shuffler D L k)

/-- Applied to the two keep maps this is the mask identity. -/
theorem natural (T : Shuffler D' L' k) (F : Model.Map D D') (G : Model.Map L L')
    (h : ∀ {m} (u : Fin (m+1) → Fin (k+1)) (x : D.obj m),
      G.f (S.run u x) = T.run u (F.f x)) (z : D.A) :
    G.linear (S.eval z) = T.eval (F.linear z) := by
  apply on_gen (f := G.linear.comp S.eval) (g := T.eval.comp F.linear)
  intro m x
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, F.linear_gen,
    S.eval_gen, T.eval_gen, raw, raw, draw_target]
  simp only [G.linear_red, h, F.pull]

/-- The two maps on a face can have opposite variance. -/
theorem facets (u : Fin (l+1) → Fin (k+1)) (T : Shuffler D' L' l)
    (F : Model.Map D D') (G : Model.Map L' L)
    (h : ∀ {m} (v : Fin (m+1) → Fin (l+1)) (x : D.obj m),
      S.run (u ∘ v) x = G.f (T.run v (F.f x))) (z : D.A) :
    (S.restrict u).eval z = G.linear (T.eval (F.linear z)) := by
  apply on_gen (f := (S.restrict u).eval) (g := G.linear.comp (T.eval.comp F.linear))
  intro m x
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, F.linear_gen,
    eval_gen, T.eval_gen, raw, raw, draw_target]
  simp only [restrict_run, G.linear_red, h, F.pull]

private lemma point_left {X Y : Type} (x : X) (ys : List Y) (hy : ys ≠ []) :
    Tuples.shuffle [x] ys = Tuples.word (ys.map fun y => (x,y)) := by
  cases ys with
  | nil => exact (hy rfl).elim
  | cons y ys =>
    clear hy
    induction ys generalizing y with
    | nil => rw [Tuples.shuffle_cons]; simp [Tuples.terminal]
    | cons z zs ih =>
      rw [Tuples.shuffle_cons, Tuples.shuffle_nil, List.length_nil, Refinement.sign_zero, ih]
      simp [Tuples.terminal]

variable (S₀ : Shuffler D L 0)

def static : Model.Map D L where
  f x := S₀.run (fun _ => 0) x
  based _ := S₀.based _
  pull x v := S₀.pull (fun _ => 0) x v

theorem eval_zero_gen (x : D.obj m) : S₀.eval (gen x) = red (S₀.static.f x) := by
  have he : ord 0 = [0] := by simp [ord, List.ofFn_succ]
  have hn : ord m ≠ [] := List.ne_nil_of_length_pos (by rw [ord_length]; omega)
  rw [eval_gen, he, point_left _ _ hn, raw, ord, List.map_ofFn, draw_vector]
  change red (S₀.run (fun _ => 0) (D.pull x id)) = _
  rw [D.identity]
  rfl

theorem eval_zero (z : D.A) : S₀.eval z = S₀.static.linear (D.clean z) := by
  apply on_gen (f := S₀.eval) (g := S₀.static.linear.comp D.clean)
  intro m x
  rw [AddMonoidHom.comp_apply, eval_zero_gen, clean_gen, Map.linear_red]

theorem static_eq (F : Model.Map D L)
    (h : ∀ {m} (u : Fin (m+1) → Fin 1) (x : D.obj m), S₀.run u x = F.f x)
    {z : D.A} (hz : z ∈ D.grade m) : S₀.eval z = F.linear z := by
  apply eq_of_span (f := S₀.eval) (g := F.linear) _ hz
  rintro _ ⟨x, rfl⟩
  rw [eval_red, eval_zero_gen, F.linear_red]
  exact congrArg red (h _ _)

theorem d_zero (x : D.A) : L.d (S₀.eval x) = S₀.eval (D.d x) := by
  rw [eval_zero, eval_zero, S₀.static.commute, clean_d]

end HTRange.R.Shuffler
