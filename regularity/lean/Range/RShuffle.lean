import Range.RShuffleNat

/-! The unnormalized Leibniz rule for a family of moving charts.
The horizontal argument is first, so the vertical term has sign (-1)^k.
The auxiliary empty tuple in the shuffle formula draws to zero. -/
noncomputable section
namespace HTRange.R.Shuffler
open FiniteOrderTools FiniteOrderTools.Placement.Linear
open Refinement Model Pairing AffinePlot.Stairs

variable {D L : Model} {k l m : ℕ} (S : Shuffler D L k)

private theorem raw_d (x : D.obj m) (z : Tuples.Raw (Fin (k+1) × Fin (m+1))) :
    L.d (S.raw x z) = S.raw x (Tuples.boundary _ z) := by
  apply draw_boundary (fun _ v => red (S.run (Prod.fst ∘ v) (D.pull x (Prod.snd ∘ v))))
    L.d _ _ z
  · intro v
    exact d_bottom (L.grade_le _ (red_mem _))
  · intro j v
    simp only [d_red, ← S.pull, D.comp, Function.comp_def]

private theorem exceptional (x : D.obj m) (u : List (Fin (k+1))) (v : List (Fin (m+1))) :
    S.raw x (Tuples.exceptional u v) = 0 := by
  cases u <;> cases v <;> simp only [Tuples.exceptional, map_zero]
  rename_i i is j js
  cases is <;> cases js <;> simp only [Tuples.terminal, map_zero]
  exact draw_empty _

private theorem raw_hor (x : D.obj m) (u : Fin (l+1) → Fin (k+1))
    (z : Tuples.Raw (Fin (l+1) × Fin (m+1))) :
    S.raw x (Tuples.reindex (Prod.map u id) z) = (S.restrict u).raw x z := by
  rw [raw, raw, draw_reindex]
  rfl

private theorem raw_ver (x : D.obj m) (v : Fin (l+1) → Fin (m+1))
    (z : Tuples.Raw (Fin (k+1) × Fin (l+1))) :
    S.raw x (Tuples.reindex (Prod.map id v) z) = S.raw (D.pull x v) z := by
  rw [raw, raw, draw_reindex]
  simp only [D.comp, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq]

private theorem hor_single (x : D.obj m) (u : Fin (l+1) → Fin (k+1)) :
    S.raw x (Tuples.shuffle (List.ofFn u) (ord m)) = (S.restrict u).eval (gen x) := by
  rw [eval_gen, ← S.raw_hor, Tuples.reindex_shuffle, List.map_id]
  simp only [ord, List.map_ofFn, Function.comp_id]

private theorem ver_single (x : D.obj m) (v : Fin (l+1) → Fin (m+1)) :
    S.raw x (Tuples.shuffle (ord k) (List.ofFn v)) = S.eval (gen (D.pull x v)) := by
  rw [eval_gen, ← S.raw_ver, Tuples.reindex_shuffle, List.map_id]
  simp only [ord, List.map_ofFn, Function.comp_id]

private theorem ord_faces (a : ℕ) :
    Tuples.faces (ord (a+1)) = ∑ i : Fin (a+2), (-1 : ℤ)^i.val •
      Tuples.word (List.ofFn i.succAbove) :=
  vector_faces (id : Fin (a+2) → Fin (a+2))

private theorem vertical (x : D.obj m) :
    S.raw x (Tuples.rightFactor (ord k) (Tuples.faces (ord m))) = S.eval (D.d (gen x)) := by
  cases m with
  | zero =>
    have he : ord 0 = [0] := by simp [ord, List.ofFn_succ]
    rw [he, Tuples.faces_cons, Tuples.faces_nil, map_zero, sub_zero, Tuples.rightFactor_word,
      Tuples.shuffle_nil', map_zero, d_vertex, map_zero]
  | succ m =>
    rw [d_succ, map_sum, ord_faces, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul, map_zsmul, map_zsmul, Tuples.rightFactor_word]
    exact congrArg (fun a => (-1 : ℤ)^i.val • a) (S.ver_single x i.succAbove)

private theorem sign_pow (r : ℕ) (z : L.A) :
    Refinement.sign _ r z = (-1 : ℤ)^r • z := by
  induction r with
  | zero => rw [Refinement.sign_zero, pow_zero, one_smul]
  | succ r ih => rw [Refinement.sign_succ, ih, pow_succ, mul_neg_one, neg_smul]

variable (S₁ : Shuffler D L (k+1))

private theorem horizontal (x : D.obj m) :
    S₁.raw x (Tuples.left (ord m) (Tuples.faces (ord (k+1)))) =
      ∑ j : Fin (k+2), (-1 : ℤ)^j.val • (S₁.restrict j.succAbove).eval (gen x) := by
  rw [ord_faces, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul, map_zsmul, Tuples.left_word]
  exact congrArg (fun a => (-1 : ℤ)^j.val • a) (S₁.hor_single x j.succAbove)

theorem d_succ_gen (x : D.obj m) :
    L.d (S₁.eval (gen x)) =
      (∑ j : Fin (k+2), (-1 : ℤ)^j.val • (S₁.restrict j.succAbove).eval (gen x)) +
        (-1 : ℤ)^(k+1) • S₁.eval (D.d (gen x)) := by
  rw [eval_gen, raw_d, Tuples.shuffle_boundary, map_add, map_add, sign_natural,
    horizontal, vertical, exceptional, add_zero, ord_length, Nat.add_sub_cancel, sign_pow]

theorem d_succ (x : D.A) :
    L.d (S₁.eval x) =
      (∑ j : Fin (k+2), (-1 : ℤ)^j.val • (S₁.restrict j.succAbove).eval x) +
        (-1 : ℤ)^(k+1) • S₁.eval (D.d x) := by
  let H : D.A →+ L.A :=
    ∑ j : Fin (k+2), (-1 : ℤ)^j.val • (S₁.restrict j.succAbove).eval
  have hH (z : D.A) : H z =
      ∑ j : Fin (k+2), (-1 : ℤ)^j.val • (S₁.restrict j.succAbove).eval z := by
    simp only [H, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply]
  rw [← hH]
  apply on_gen (f := L.d.comp S₁.eval) (g := H + (-1 : ℤ)^(k+1) • S₁.eval.comp D.d)
  intro m v
  rw [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, AddMonoidHom.smul_apply,
    AddMonoidHom.comp_apply, hH, d_succ_gen]

end HTRange.R.Shuffler
