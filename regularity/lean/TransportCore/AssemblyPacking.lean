import TransportCore.AssemblyArrays

/-!
# Placement on a chart domain

The domain consists of simultaneous chains already fitting all charts.
A finite repair acts by a chain map on the larger complex. Its prism
on a chain already fitting the charts must be available inside the
domain. These two prisms may differ. No assertion about the homology
of a restricted infinite complement is required.
-/

namespace FiniteOrderTools.Assembly
noncomputable section

variable {I G V A : Type} [AddCommGroup V] [AddCommGroup G] [AddCommGroup A]
  {X : Complex V} {Y : Complex A}

def identity (X : Complex V) : ChainMap X X where
  f := AddMonoidHom.id V
  grade _ _ h := h
  commute _ _ _ := rfl

structure Domain (X : Complex V) where
  fit : ℕ → AddSubgroup V
  small : ∀ n, fit n ≤ X.chain n
  down : ∀ n, ∀ z ∈ fit (n+1), X.d z ∈ fit n

namespace Domain

variable (D : Domain X)

def C : Complex V where
  chain := D.fit
  d := X.d
  down := D.down
  sq n _ hz := X.sq n _ (D.small _ hz)

def incl : ChainMap D.C X where
  f := AddMonoidHom.id V
  grade _ _ hz := D.small _ hz
  commute _ _ _ := rfl

/-- Only a finite list of input chains needs to fit after repair.
The second prism is allowed to depend on the already-fitting cycle. -/
structure Repair (p : ℕ) (n : ℕ) (u : V) where
  shrink : ChainMap X X
  fits : shrink.f u ∈ D.fit n
  prism : V →+ V
  lower : V →+ V
  grade : ∀ z ∈ X.chain p, prism z ∈ X.chain (p+1)
  formula : ∀ z ∈ X.chain p, shrink.f z - z = X.d (prism z) + lower (X.d z)
  inside : ∀ z ∈ D.C.cycles p, ∃ a b : V →+ V, a z ∈ D.fit (p+1) ∧
    shrink.f z - z = X.d (a z) + b (X.d z)

def Repairable (p : ℕ) : Prop :=
  ∀ n, ∀ u ∈ X.chain n, Nonempty (D.Repair p n u)

variable {p : ℕ}

theorem onto (h : D.Repairable p) : Function.Surjective (D.incl.map p) := by
  apply (D.incl.map_surjective_iff p).mpr
  intro z hz
  obtain ⟨hz',dz⟩ := (X.cycle _).mp hz
  obtain ⟨r⟩ := h _ _ hz'
  have a : r.shrink.f z ∈ D.C.cycles p :=
    ⟨r.fits,(r.shrink.onCycles p hz).2⟩
  refine ⟨_,a,_,r.grade _ hz',?_⟩
  change X.d (r.prism z) = r.shrink.f z - z
  rw [r.formula _ hz',dz,map_zero,add_zero]

theorem one_to_one (h : D.Repairable p) : Function.Injective (D.incl.map p) := by
  apply (D.incl.map_injective_iff p).mpr
  rintro z hz ⟨v,hv,dv⟩
  obtain ⟨r⟩ := h _ _ hv
  obtain ⟨a,b,ha,ea⟩ := r.inside _ hz
  rw [show X.d z = 0 from hz.2,map_zero,add_zero] at ea
  refine ⟨_,(D.fit _).sub_mem r.fits ha,?_⟩
  change X.d (r.shrink.f v - a z) = z
  rw [map_sub,r.shrink.commute _ _ hv,show X.d v = z from dv,← ea,sub_sub_cancel]

def iso (h : D.Repairable p) : D.C.H p ≃+ X.H p :=
  AddEquiv.ofBijective _ ⟨D.one_to_one h,D.onto h⟩

/-- Restricting a fitting chain to a subfamily still fits. -/
def Respects (M : Masks X I) : Prop :=
  ∀ S, ∀ n, ∀ z ∈ D.fit n, (M.cut S).f z ∈ D.fit n

def masks (M : Masks X I) (h : D.Respects M) : Masks D.C I where
  cut S := {
    f := (M.cut S).f
    grade := h S
    commute := fun _ _ hz => (M.cut S).commute _ _ (D.small _ hz) }
  empty _ _ hz := M.empty _ _ (D.small _ hz)
  full _ _ hz := M.full _ _ (D.small _ hz)
  meet _ _ _ _ hz := M.meet _ _ _ _ (D.small _ hz)

lemma incl_masks (M : Masks X I) (h : D.Respects M) (S : Set I) (z : D.C.H p) :
    D.incl.map p (((D.masks M h).cut S).map p z) =
    (M.cut S).map p (D.incl.map p z) := by
  obtain ⟨x,rfl⟩ := D.C.cls_surj p z
  rfl

theorem detect (M : Masks X I) (h : D.Respects M) (hr : D.Repairable p)
    (hd : M.Detect p) : (D.masks M h).Detect p := by
  intro S z a b
  apply D.one_to_one hr
  rw [map_zero]
  apply hd S <;> rw [← D.incl_masks M h]
  · rw [a,map_zero]
  · rw [b,map_zero]

end Domain

/-- Chart data before passing to actual placed classes. -/
structure Packing (L : Slots I G V) (Y : Complex A) (p : ℕ) where
  region : Domain L.X
  fits : region.Respects L.mask
  repair : region.Repairable p
  product : L.mask.Detect p
  pack : ChainMap region.C Y

namespace Packing

variable {L : Slots I G V} {p : ℕ} (F : Packing L Y p)

def recover : F.region.C.H p ≃+ L.Q.H p :=
  (F.region.iso F.repair).trans (L.comparison p F.product)

def value : L.Q.H p →+ Y.H p :=
  (F.pack.map p).comp F.recover.symm.toAddMonoidHom

lemma on_ready (z : F.region.C.H p) : F.value (F.recover z) = F.pack.map p z := by
  change F.pack.map p (F.recover.symm (F.recover z)) = _
  rw [AddEquiv.symm_apply_apply]

lemma fitting_cycle (z : F.region.C.cycles p) :
    F.value (L.Q.cls p (L.project.cyc p (F.region.incl.cyc p z))) =
    Y.cls p (F.pack.cyc p z) :=
  F.on_ready (F.region.C.cls p z)

def masks := F.region.masks L.mask F.fits

lemma detect : F.masks.Detect p := F.region.detect L.mask F.fits F.repair F.product

/-- Invariance via a change of charts on a common refinement.
The test complexes can be restricted to the needed support. -/
lemma compatible {B : Type} [AddCommGroup B] {D : Complex B} (E : Packing L Y p)
    (a : ChainMap D F.region.C) (b : ChainMap D E.region.C)
    (r s : B →+ A)
    (hr : ∀ z ∈ D.chain p, r z ∈ Y.chain (p+1))
    (h : ∀ z ∈ D.chain p, F.pack.f (a.f z) - E.pack.f (b.f z) = Y.d (r z) + s (D.d z))
    (x : D.H p) :
    F.value (F.recover (a.map p x)) = E.value (E.recover (b.map p x)) := by
  rw [F.on_ready,E.on_ready,← ChainMap.comp_map,← ChainMap.comp_map]
  exact (F.pack.comp a).compare_prism p (E.pack.comp b) r s hr h x

end Packing

end
end FiniteOrderTools.Assembly
