import Range.RCuts

/-! Local chain models for a semisimplicial family of small parameter
words. Faces transfer an input covariantly and an output in reverse. -/
noncomputable section
namespace HTRange.R
open FiniteOrderTools.Placement.Linear

structure Carrier (W : ℕ → Type) (p : ℕ) where
  D : ∀ {k}, W k → Model
  L : ∀ {k}, W k → Model
  A : ∀ {k}, W k → Type
  P : ∀ {k} (w : W k), Cuts (D w) (A w)
  Q : ∀ {k} (w : W k), Cuts (L w) (A w)
  contract : ∀ {k} (w : W k), Contract (Q w) p
  face : ∀ {k}, W (k+1) → Fin (k+2) → W k
  F : ∀ {k} (w : W (k+1)) (i : Fin (k+2)), Model.Map (D w) (D (face w i))
  G : ∀ {k} (w : W (k+1)) (i : Fin (k+2)), Model.Map (L (face w i)) (L w)
  image : ∀ {k} (w : W (k+1)) (i : Fin (k+2)), Set (A w) → Set (A (face w i))
  F_keep : ∀ {k} (w : W (k+1)) (i : Fin (k+2)) (S : Set (A w))
    {m} {x : (D w).A}, x ∈ (D w).grade m →
    (F w i).linear (((P w).keep S).linear x) =
      ((P (face w i)).keep (image w i S)).linear ((F w i).linear x)
  G_keep : ∀ {k} (w : W (k+1)) (i : Fin (k+2)) (S : Set (A w))
    {m} {x : (L (face w i)).A}, x ∈ (L (face w i)).grade m →
    ((Q w).keep S).linear ((G w i).linear x) =
      (G w i).linear (((Q (face w i)).keep (image w i S)).linear x)
  F_mixed : ∀ {k} (w : W (k+1)) (i : Fin (k+2)) {m} {x : (D w).A},
    x ∈ (D w).grade m → (P w).Mixed x → (P (face w i)).Mixed ((F w i).linear x)
  diamond : ∀ {k} (w : W (k+2)) (i a : Fin (k+3)) (j b : Fin (k+2)),
    i.succAbove ∘ j.succAbove = a.succAbove ∘ b.succAbove →
    ∀ (U : ∀ v : W k, (D v).A →+ (L v).A) (x : (D w).A),
      (G w i).linear ((G (face w i) j).linear
        (U (face (face w i) j) ((F (face w i) j).linear ((F w i).linear x)))) =
      (G w a).linear ((G (face w a) b).linear
        (U (face (face w a) b) ((F (face w a) b).linear ((F w a).linear x))))

end HTRange.R
