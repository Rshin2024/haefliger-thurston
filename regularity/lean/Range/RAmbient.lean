import Range.RAtlas

/-! Passing to the global complex after correcting on each small carrier.
The reverse map drops irrelevant child pieces. On a transferred input
this erasure acts identically on the corrected evaluation. -/
noncomputable section
namespace HTRange.R.Atlas
open FiniteOrderTools.Placement.Linear

variable {p B m k : ℕ} {ρ : ℝ} {S : System p B} (D : Atlas S ρ)
    {E U : ∀ k, D.carrier.Ops k}

theorem child (h : D.carrier.Eval U) (w : SmallCell p B ρ (k+1))
    (i : Fin (k+2)) {x : (S.D w.first).A} (hx : x ∈ (S.D w.first).grade m) :
    (D.J w).linear ((D.carrier.G w i).linear
      (U k (w.face i) ((S.push (w.faceArrow i)).linear x))) =
    (D.J (w.face i)).linear (U k (w.face i) ((S.push (w.faceArrow i)).linear x)) := by
  refine (D.read w i.succAboveOrderEmb _).trans ?_
  apply congrArg (D.J (w.face i)).linear
  have hy := (S.push (w.faceArrow i)).grade hx
  refine (h.mask (w.face i) (D.image (w.faceArrow i) Set.univ) hy).trans ?_
  apply congrArg (U k (w.face i))
  exact (D.push_keep (w.faceArrow i) Set.univ hx).symm.trans
    (congrArg (S.push (w.faceArrow i)).linear ((D.P w.first).all hx))

def ambient (h : D.carrier.Corrected E U) : NativeEval S ρ where
  eval {k} w := (D.J w).linear.comp (U k w)
  grade := by
    intro k m w x hx
    exact (D.J w).grade (h.grade w hx)
  zero_d := by
    intro m w x hx
    rw [AddMonoidHom.comp_apply, Model.Map.commute, h.eq w hx, Carrier.bound_zero]
    simp only [Pi.zero_apply, AddMonoidHom.zero_apply, pow_zero, one_smul, zero_add,
      AddMonoidHom.comp_apply]
  succ_d := by
    intro k m w x hx
    rw [AddMonoidHom.comp_apply, Model.Map.commute, h.eq w hx, Carrier.bound_succ,
      Carrier.delta_apply, map_add, map_zsmul, map_sum]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_zsmul, D.child h.toEval w i hx]
    rfl
  mixed := by
    intro k m w x hm hx hz
    rw [AddMonoidHom.comp_apply, h.mixed w hm hx ((D.mixed w.first _).mp hz), map_zero]
  mixed_push := by
    intro s t a m x hx hz
    exact (D.mixed _ _).mpr (D.push_mixed a hx ((D.mixed _ _).mp hz))

theorem ambient_single (h : D.carrier.Corrected E U) (w : SmallCell p B ρ 0)
    (a : D.atoms w.first) {x : (S.D w.first).A} (hx : x ∈ (S.D w.first).grade m)
    (ha : ((D.P w.first).keep {a}).linear x = x) :
    (D.ambient h).eval w x = (D.J w).linear (E 0 w x) :=
  congrArg (D.J w).linear (h.single w a hx ha)

end HTRange.R.Atlas
