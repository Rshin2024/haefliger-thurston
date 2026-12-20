import FirstOrder.ACycleFit
import FirstOrder.AChainDef
import FirstOrder.AScale
import FirstOrder.ARetime
import FirstOrder.ASimMove

/-! On a root column, packing is a change of spatial coordinates after
a retiming of the closed simplex. Both operations reflect boundaries. -/
noncomputable section
namespace HTFirst.A
open FiniteTransport FiniteOrderTools.Placement.Linear

variable {n k p : ℕ} {I T : Type}

/-- A packed root generator has the transported value everywhere. The other
active balls in the same row carry idle transports. -/
theorem packed_root (L : Place n I T) (t : T) (ha : ∀ i, L.active i t)
    (x : Arr n I k) (hx : ∀ i, Fit (L.P (i,t)) (x.val i)) :
    packed L ((root n I t).f x) =
      (move (fun i => L.c i t) (fun i => L.l i t) (fun i => L.hl i t)).f (retime x) := by
  let F := move (fun i => L.c i t) (fun i => L.l i t) (fun i => L.hl i t)
  have hfix (i : I) (a b : Δ k) (y : E n) (hy : y ∉ L.ball i t) :
      ((F.f (retime x)).val i).val a b y = y := by
    obtain ⟨f,hf⟩ := scaled (hx i) (L.c i t) (L.l i t) (L.hl i t)
    exact sub_eq_zero.mp ((hf.value a b y).symm.trans (hf.off ((a.val,b.val),y) hy))
  have h : Packs L ((root n I t).f x) (F.f (retime x)) := by
    constructor
    · intro i s hs a b y hy
      by_cases hst : s = t
      · subst s
        rw [root_apply t x i]
        rfl
      · have hyt : y ∉ L.ball i t :=
          Set.disjoint_left.mp (L.sep i hst hs (ha i)) hy
        rw [hfix i a b y hyt, root_out t x i s hst]
        exact ((L.chart i s).apply_symm_apply y).symm
    · intro i a b y hy
      exact hfix i a b y (hy t (ha i))
  exact (packed_spec ⟨_,h⟩).unique h

/-- The root identity is linear on the fitted subgroup. -/
theorem pack_root (L : Place n I T) (t : T) (ha : ∀ i, L.active i t)
    {z : (X n I).A} (hf : z ∈ Fits (n := n) (fun i => L.P (i,t))) :
    pack L ((root n I t).linear z) =
      (move (fun i => L.c i t) (fun i => L.l i t) (fun i => L.hl i t)).linear
        (rt n I z) := by
  refine fits_eq (f := (pack L).comp (root n I t).linear)
    (g := (move (fun i => L.c i t) (fun i => L.l i t) (fun i => L.hl i t)).linear.comp
      (rt n I)) hf ?_
  intro k x hx
  let F := move (fun i => L.c i t) (fun i => L.l i t) (fun i => L.hl i t)
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    (root n I t).linear_gen (n := k) x, pack_gen_obj L, rt_gen x,
    F.linear_gen (n := k) (retime x), packed_root L t ha x hx]

/-- Packing in one active column reflects zero in reduced homology. -/
theorem root_reflect (L : Place n I T) (t : T) (ha : ∀ i, L.active i t)
    (z : (X n I).complex.cycles p)
    (hf : z.val ∈ Fits (n := n) (fun i => L.P (i,t)))
    (hb : pack L ((root n I t).linear z.val) ∈ (X n I).complex.bounds p) :
    z.val ∈ (X n I).complex.bounds p := by
  rw [pack_root L t ha hf, move_bounds_iff] at hb
  have h := ((X n I).complex.bounds p).sub_mem hb (rt_homol z)
  rwa [sub_sub_cancel] at h

end HTFirst.A
