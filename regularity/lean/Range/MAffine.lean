import Range.MTypes

/-! # Continuous reparametrization of the based plots and marked tuples -/
noncomputable section
namespace HTRange
open FiniteTransport Equiv Critical.Component Critical.Shift

variable {n r k j : ℕ} {M : Marks} {U : Set (E n)}

def XObj.reparam (x : XObj n r U k) (f : Δ j → Δ k) (hf : Continuous f) :
    XObj n r U j := by
  refine ⟨Plot.normalize (x.val.val ∘ f) (x.val.regular.precomp hf), ?_⟩
  obtain ⟨L, hc, hL, hs⟩ := x.property
  exact ⟨L, hc, hL, fun t => (hs (f t)).mul (hs (f (origin j))).inv⟩

theorem XObj.reparam_val (x : XObj n r U k) (f : Δ j → Δ k) (hf : Continuous f)
    (t : Δ j) : (x.reparam f hf).val.val t =
      x.val.val (f t) * (x.val.val (f (origin j)))⁻¹ := rfl

namespace YObj

private theorem moved_reparam (x : YObj n r M U k) (f : Δ j → Δ k) (hf : Continuous f)
    (i : M.B) :
    moved (x.base.reparam f hf) (fun l => (x.entry i l).reparam f hf) ⊆
      x.base.val.val (f (origin j)) '' x.active i := by
  rintro a ⟨l, s, hs⟩
  let p := x.base.val.val (f (origin j))
  let q := (x.entry i l).val.val (f (origin j))
  refine ⟨p.symm a, ?_, p.apply_symm_apply a⟩
  by_contra ha
  have he (t : Δ k) :
      (x.entry i l).val.val t (p.symm a) = x.base.val.val t (p.symm a) := by
    by_contra h
    exact ha ⟨l,t,h⟩
  have hq : q.symm a = p.symm a := q.injective
    ((q.apply_symm_apply a).trans ((he (f (origin j))).trans (p.apply_symm_apply a)).symm)
  apply hs
  change (x.entry i l).val.val (f s) (q.symm a) = x.base.val.val (f s) (p.symm a)
  rw [hq, he]

def reparam (x : YObj n r M U k) (f : Δ j → Δ k) (hf : Continuous f) :
    YObj n r M U j where
  base := x.base.reparam f hf
  entry i l := (x.entry i l).reparam f hf
  disjoint := by
    intro i i' hi
    apply Set.disjoint_left.mpr
    intro a ha ha'
    obtain ⟨b,hb,rfl⟩ := moved_reparam x f hf i ha
    obtain ⟨b',hb',he⟩ := moved_reparam x f hf i' ha'
    have hbb := (x.base.val.val (f (origin j))).injective he
    exact Set.disjoint_left.mp (x.disjoint hi) hb (hbb ▸ hb')

theorem active_reparam (x : YObj n r M U k) (f : Δ j → Δ k) (hf : Continuous f)
    (i : M.B) :
    (x.reparam f hf).active i ⊆ x.base.val.val (f (origin j)) '' x.active i :=
  moved_reparam x f hf i

theorem allActive_reparam (x : YObj n r M U k) (f : Δ j → Δ k) (hf : Continuous f) :
    (x.reparam f hf).allActive ⊆ x.base.val.val (f (origin j)) '' x.allActive := by
  rintro a ⟨i,hi⟩
  obtain ⟨b,hb,rfl⟩ := x.active_reparam f hf i hi
  exact ⟨b, ⟨i,hb⟩, rfl⟩

/-- After changing the initial vertex, compare marks in the old base coordinates. -/
theorem w_reparam (x : YObj n r M U k) (f : Δ j → Δ k) (hf : Continuous f)
    (i : M.B) (l : Fin (M.len i)) (s : Δ j) :
    (x.reparam f hf).w i l s =
      x.base.val.val (f (origin j)) * (x.w i l (f s) * (x.w i l (f (origin j)))⁻¹) *
        (x.base.val.val (f (origin j)))⁻¹ := by
  simp only [w, reparam, XObj.reparam_val, mul_inv_rev, inv_inv, mul_assoc,
    mul_inv_cancel, mul_one]

private theorem w_on_all (x : YObj n r M U k)
    (i : M.B) (l : Fin (M.len i)) (s : Δ k) : Supported x.allActive (x.w i l s) := by
  intro a ha
  by_contra h
  exact ha ⟨i, (x.mem_active i a).mpr ⟨l,s,h⟩⟩

private theorem conjugate_eq {V : Set (E n)} {p q g : Perm (E n)}
    (e : Set.EqOn p q V) (h : Supported V g) :
    p * g * p⁻¹ = q * g * q⁻¹ := by
  apply Perm.ext
  intro t
  change p (g (p.symm t)) = q (g (q.symm t))
  by_cases hp : p.symm t ∈ V
  · have eq : q.symm t = p.symm t :=
      q.injective ((q.apply_symm_apply t).trans ((p.apply_symm_apply t).symm.trans (e hp)))
    rw [eq]
    exact e (h.maps hp)
  · have hq : q.symm t ∉ V := by
      intro h'
      have eq : q.symm t = p.symm t :=
        p.injective (((e h').trans (q.apply_symm_apply t)).trans (p.apply_symm_apply t).symm)
      exact hp (eq ▸ h')
    rw [h _ hp, h _ hq, p.apply_symm_apply, q.apply_symm_apply]

theorem Same.reparam {x y : YObj n r M U k} (h : x.Same y) (f : Δ j → Δ k)
    (hf : Continuous f) : (x.reparam f hf).Same (y.reparam f hf) := by
  constructor
  · intro i l s
    rw [w_reparam, w_reparam, ← h.1 i l (f s), ← h.1 i l (f (origin j))]
    exact conjugate_eq (h.2 _) ((x.w_on_all i l _).mul (x.w_on_all i l _).inv)
  · intro s a ha
    obtain ⟨b, hb, rfl⟩ := x.allActive_reparam f hf ha
    let p := x.base.val.val (f (origin j))
    let q := y.base.val.val (f (origin j))
    have he : p b = q b := h.2 _ hb
    change x.base.val.val (f s) (p.symm (p b)) = y.base.val.val (f s) (q.symm (p b))
    rw [p.symm_apply_apply, he, q.symm_apply_apply]
    exact h.2 _ hb

end YObj
end HTRange
