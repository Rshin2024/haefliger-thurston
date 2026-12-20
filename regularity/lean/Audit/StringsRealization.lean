import Audit.Strings
import Audit.Realization

/-!
# Passing the adjacent-arrow comparison to the exact face quotient

The maps retain the simplex weights. The only naturality requirement for
descent is compatibility with deletion of one vertex.
-/

noncomputable section
namespace RegularityProfile.Audit

section Comparison

variable {N P : ℕ → Type}
  [∀ k, TopologicalSpace (N k)] [∀ k, TopologicalSpace (P k)]
  (d : ∀ k, V (k+1) → N (k+1) → N k)
  (e : ∀ k, V (k+1) → P (k+1) → P k)

/-- Apply the given continuous maps on labels, preserving all weights. -/
def fatMap (u : ∀ k, C(N k, P k))
    (h : ∀ k i x, u k (d k i x) = e k i (u (k+1) x)) :
    C(Quot (Face d), Quot (Face e)) :=
  fatDesc d (fun k => ⟨fun z => fatCell e k (z.1,u k z.2),
    (fatCell_continuous e k).comp (continuous_fst.prodMk ((u k).continuous.comp continuous_snd))⟩)
    (by
      intro k i t a
      change fatCell e (k+1) (stdSimplex.map i.succAbove t,u (k+1) a) =
        fatCell e k (t,u k (d k i a))
      rw [fatCell_glue, h])

theorem fatMap_cell (u : ∀ k, C(N k, P k))
    (h : ∀ k i x, u k (d k i x) = e k i (u (k+1) x))
    (k : ℕ) (t : Δ k) (x : N k) :
    fatMap d e u h (fatCell d k (t,x)) = fatCell e k (t,u k x) := rfl

variable (u : ∀ k, N k ≃ₜ P k)
  (h : ∀ k i x, u k (d k i x) = e k i (u (k+1) x))

include h in
private theorem inverse_faces (k : ℕ) (i : V (k+1)) (y : P (k+1)) :
    (u k).symm (e k i y) = d k i ((u (k+1)).symm y) := by
  apply (u k).injective
  rw [Homeomorph.apply_symm_apply, h, Homeomorph.apply_symm_apply]

/-- A degreewise homeomorphism commuting with faces induces a homeomorphism
on the fat realizations, without further separation or degeneracy hypotheses. -/
def fatHomeo : Quot (Face d) ≃ₜ Quot (Face e) := by
  let f := fatMap d e (fun k => ⟨u k,(u k).continuous⟩) h
  let g := fatMap e d (fun k => ⟨(u k).symm,(u k).symm.continuous⟩)
    (inverse_faces d e u h)
  refine ⟨⟨f,g,?_,?_⟩,f.continuous,g.continuous⟩
  · intro z
    induction z using Quot.ind with
    | mk a =>
      obtain ⟨k,t,x⟩ := a
      exact congrArg (fun y => fatCell d k (t,y)) ((u k).symm_apply_apply x)
  · intro z
    induction z using Quot.ind with
    | mk a =>
      obtain ⟨k,t,x⟩ := a
      exact congrArg (fun y => fatCell e k (t,y)) ((u k).apply_symm_apply x)

theorem fatHomeo_cell (k : ℕ) (t : Δ k) (x : N k) :
    fatHomeo d e u h (fatCell d k (t,x)) = fatCell e k (t,u k x) := rfl

theorem fatHomeo_symm_cell (k : ℕ) (t : Δ k) (y : P k) :
    (fatHomeo d e u h).symm (fatCell e k (t,y)) = fatCell d k (t,(u k).symm y) := rfl

end Comparison

variable [Regularity]

abbrev BGermString (n : ℕ) := Quot (Face (stringFace n))

def germRealizationHomeo (n : ℕ) : BGamma n ≃ₜ BGermString n :=
  fatHomeo (germFace n) (stringFace n) (germStringHomeo n)
    (fun _ i x => germStringHomeo_face x i)

theorem germRealizationHomeo_cell (n k : ℕ) (t : Δ k) (x : GermNerve n k) :
    germRealizationHomeo n (fatCell (germFace n) k (t,x)) =
      fatCell (stringFace n) k (t,germStringHomeo n k x) := rfl

theorem germRealizationHomeo_symm_cell (n k : ℕ) (t : Δ k) (x : GermString n k) :
    (germRealizationHomeo n).symm (fatCell (stringFace n) k (t,x)) =
      fatCell (germFace n) k (t,(germStringHomeo n k).symm x) := rfl

end RegularityProfile.Audit

