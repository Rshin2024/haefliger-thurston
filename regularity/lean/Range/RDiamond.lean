import Range.RCarrier

/-! # Coherence under double restriction

Nested selections agree with their composite at the level of words.
We transfer this identity through the two chain maps and through an
arbitrary additive operator indexed by the final word. -/
noncomputable section
namespace HTRange.R
open FiniteOrderTools.Placement.Linear

/-- Pointwise comparison of additive maps with equal output models. -/
theorem add_heq_out {M N N' : Model} (e : N = N')
    {f : M.A →+ N.A} {g : M.A →+ N'.A}
    (h : ∀ x, HEq (f x) (g x)) : HEq f g := by
  subst N'
  exact heq_of_eq (AddMonoidHom.ext (fun x => eq_of_heq (h x)))

/-- Pointwise comparison of additive maps with equal input models. -/
theorem add_heq_in {M M' N : Model} (e : M = M')
    {f : M.A →+ N.A} {g : M'.A →+ N.A}
    (h : ∀ (x : M.A) (y : M'.A), HEq x y → f x = g y) : HEq f g := by
  subst M'
  exact heq_of_eq (AddMonoidHom.ext (fun x => h x x HEq.rfl))

/-- For model maps with equal output models only generators need checking. -/
theorem linear_heq_out {M N N' : Model} (e : N = N')
    {f : Model.Map M N} {g : Model.Map M N'}
    (h : ∀ {n} (x : M.obj n), HEq (f.f x) (g.f x)) :
    HEq f.linear g.linear := by
  subst N'
  apply heq_of_eq
  apply AddMonoidHom.ext
  intro z
  apply Model.on_gen z
  intro n x
  rw [f.linear_gen, g.linear_gen, eq_of_heq (h x)]

/-- The contravariant version compares generators over equal input models. -/
theorem linear_heq_in {M M' N : Model} (e : M = M')
    {f : Model.Map M N} {g : Model.Map M' N}
    (h : ∀ {n} (x : M.obj n) (y : M'.obj n), HEq x y → f.f x = g.f y) :
    HEq f.linear g.linear := by
  subst M'
  apply heq_of_eq
  apply AddMonoidHom.ext
  intro z
  apply Model.on_gen z
  intro n x
  rw [f.linear_gen, g.linear_gen, h x x HEq.rfl]

private lemma eval_transport {I : Type} {D L : I → Model} {M N : Model}
    {a b : I} (e : a = b)
    {f : M.A →+ (D a).A} {f' : M.A →+ (D b).A}
    {g : (L a).A →+ N.A} {g' : (L b).A →+ N.A}
    (hf : HEq f f') (hg : HEq g g')
    (U : ∀ v, (D v).A →+ (L v).A) (x : M.A) :
    g (U a (f x)) = g' (U b (f' x)) := by
  subst b
  rw [eq_of_heq hf, eq_of_heq hg]

/-- The two orders of deleting vertices give the same transport, using
only composability for arbitrary order embeddings on each side. -/
theorem sub_diamond {W : ℕ → Type} (D L : ∀ {k}, W k → Model)
    (sub : ∀ {k m}, W k → (Fin (m+1) ↪o Fin (k+1)) → W m)
    (F : ∀ {k m} (c : W k) (e : Fin (m+1) ↪o Fin (k+1)), Model.Map (D c) (D (sub c e)))
    (G : ∀ {k m} (c : W k) (e : Fin (m+1) ↪o Fin (k+1)), Model.Map (L (sub c e)) (L c))
    (sub_trans : ∀ {k m l} (c : W k) (e : Fin (m+1) ↪o Fin (k+1))
      (f : Fin (l+1) ↪o Fin (m+1)), sub (sub c e) f = sub c (f.trans e))
    (Fcomp : ∀ {k m l} (c : W k) (e : Fin (m+1) ↪o Fin (k+1))
      (f : Fin (l+1) ↪o Fin (m+1)),
      HEq ((F (sub c e) f).comp (F c e)).linear (F c (f.trans e)).linear)
    (Gcomp : ∀ {k m l} (c : W k) (e : Fin (m+1) ↪o Fin (k+1))
      (f : Fin (l+1) ↪o Fin (m+1)),
      HEq ((G c e).comp (G (sub c e) f)).linear (G c (f.trans e)).linear)
    {k : ℕ} (w : W (k+2)) (i a : Fin (k+3)) (j b : Fin (k+2))
    (same : i.succAbove ∘ j.succAbove = a.succAbove ∘ b.succAbove)
    (U : ∀ v : W k, (D v).A →+ (L v).A) (x : (D w).A) :
    (G w i.succAboveOrderEmb).linear
      ((G (sub w i.succAboveOrderEmb) j.succAboveOrderEmb).linear
        (U (sub (sub w i.succAboveOrderEmb) j.succAboveOrderEmb)
          ((F (sub w i.succAboveOrderEmb) j.succAboveOrderEmb).linear
            ((F w i.succAboveOrderEmb).linear x)))) =
    (G w a.succAboveOrderEmb).linear
      ((G (sub w a.succAboveOrderEmb) b.succAboveOrderEmb).linear
        (U (sub (sub w a.succAboveOrderEmb) b.succAboveOrderEmb)
          ((F (sub w a.succAboveOrderEmb) b.succAboveOrderEmb).linear
            ((F w a.succAboveOrderEmb).linear x)))) := by
  have em : j.succAboveOrderEmb.trans i.succAboveOrderEmb =
      b.succAboveOrderEmb.trans a.succAboveOrderEmb := by
    exact DFunLike.ext _ _ (fun t => congrFun same t)
  have reduce (e : Fin (k+2) ↪o Fin (k+3)) (f : Fin (k+1) ↪o Fin (k+2)) :
      (G w e).linear ((G (sub w e) f).linear
        (U (sub (sub w e) f) ((F (sub w e) f).linear ((F w e).linear x)))) =
      (G w (f.trans e)).linear (U (sub w (f.trans e)) ((F w (f.trans e)).linear x)) := by
    rw [← Model.Map.comp_linear, ← Model.Map.comp_linear]
    exact eval_transport (D := @D k) (L := @L k) (M := D w) (N := L w)
      (sub_trans w e f) (Fcomp w e f) (Gcomp w e f) U x
  rw [reduce, reduce, em]

end HTRange.R
