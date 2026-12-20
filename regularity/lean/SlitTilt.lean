import SlitEndpoints

/-!
# Tilted frames preserving the extra passive constraints

The chart and the terminal transformation need only carry each
passive region into itself. No condition on the inverse image of a
fixed compact region is used.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.Profile
open Rapid Set Filter ThinArray.Internal Tail Tail.Bar

variable {I P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {a b : Weight I} {w : Witness a} {T : Track a b ℝ} {A : Profile I P} {p : ℕ}
  {φ ψ : I → Spatial (ℝ × P)}

def Preserves (A : Profile I P) (φ : I → Spatial (ℝ × P)) :=
  ∀ (i : I) (u R : ℝ) (z : ℝ × P), z.2 ∈ A.allows i u R → ((φ i).perm z).2 ∈ A.allows i u R

variable [FiniteDimensional ℝ P]

lemma Held.change {x : I → Diff (ℝ × P)} {u : I → ℝ}
    (h : A.Held u x) (he : A.Preserves φ) : A.Held u (rechart φ x) := by
  obtain ⟨R,hr,hR⟩ := h
  refine ⟨R,hr,?_⟩
  filter_upwards [hR] with i hi
  intro z hz
  have e : ((φ i).perm.symm z).2 ∉ A.allows i (u i) R := by
    intro hh
    have hp := he _ _ _ _ hh
    rw [Equiv.apply_symm_apply] at hp
    exact hz hp
  change (φ i).perm (Rapid.act (x i) ((φ i).perm.symm z)) = z
  rw [hi _ e,Equiv.apply_symm_apply]

def action (A : Profile I P) (g : Motion a φ) (he : A.Preserves φ) :
    A.group a →* A.group a :=
  (g.induce.comp (A.group a).subtype).codRestrict _ (fun x => by
    obtain ⟨v,hv⟩ := x.property
    apply Held.mem (w:=v) (hv.change he)
    change germAction φ x.val.val = _
    rw [← agent_germ x.val,germAction_apply])

def tilt (A : Profile I P) (h : Along T φ ψ) (he : A.Preserves ψ) :
    A.piece T.collar →* A.group a :=
  ((onStage h.cost h.adapt).comp (A.piece T.collar).subtype).codRestrict _ (fun x => by
    apply Held.mem (w:=T.collar) (Held.change x.property he)
    change germAction ψ x.val.val = _
    rw [← row_eq x.val,germAction_apply])

lemma tilt_start (h : Along T φ ψ) (he : A.Preserves ψ) :
    (A.tilt h he).comp (A.start T) = A.relax T.toGap := by
  apply MonoidHom.ext
  intro x
  exact Subtype.ext (DFunLike.congr_fun h.beginning x.val)

lemma tilt_stop (h : Along T φ ψ) (he : A.Preserves ψ) (k : A.Preserves φ) :
    (A.tilt h he).comp (A.stop T) =
      ((A.first T.collar).comp (A.stop T)).comp (A.action h.source k) := by
  apply MonoidHom.ext
  intro x
  exact Subtype.ext (DFunLike.congr_fun h.ending x.val)

lemma action_relax (V : Gap a b) (g : Motion a φ) (f : Motion b φ) (k : A.Preserves φ) :
    (A.action g k).comp (A.relax V) = (A.relax V).comp (A.action f k) := by
  apply MonoidHom.ext
  intro x
  exact Subtype.ext (Subtype.ext (rfl : germAction φ x.val.val = _))

theorem invariance (hA : A.Realized) (h : Along T φ ψ)
    (g : Motion a φ) (he : A.Preserves ψ) (k : A.Preserves φ)
    (hp : 0 < p) (low : Vanishes (A.group b) p) (z : ReducedH (A.group b) p) :
    rmap (A.action g k) p (rmap (A.relax T.toGap) p z) = rmap (A.relax T.toGap) p z := by
  have e := congrArg (rmap (A.tilt h he) p) (endpoints_equal (T:=T) hA hp low z)
  rw [rmap_comp,rmap_comp,tilt_start h he,tilt_stop h he k] at e
  have hf := congrArg (fun q => rmap q p z) (action_relax T.toGap g h.source k)
  refine (rmap_comp (A.action g k) (A.relax T.toGap) z).trans (hf.trans ?_)
  let z' := rmap (A.action h.source k) p z
  have H : rmap ((A.first T.collar).comp (A.stop T)) p z' = rmap (A.relax T.toGap) p z' :=
    (rmap_comp (A.first T.collar) (A.stop T) z').symm.trans (first_stop (T:=T) hA hp low z')
  exact (rmap_comp (A.relax T.toGap) (A.action h.source k) z).symm.trans
    (H.symm.trans ((rmap_comp ((A.first T.collar).comp (A.stop T)) (A.action h.source k) z).trans e.symm))

end HaefligerThurston.ThinArray.Slit.Profile
