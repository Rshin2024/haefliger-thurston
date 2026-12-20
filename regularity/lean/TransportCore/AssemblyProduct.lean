import TransportCore.AssemblyTensor

/-!
# Binary detection in the low-degree product range

The mixed summand is filled directly. There is no torsion or field
hypothesis and no appeal to a spectral sequence. The geometric input
for product chains consists of the reduced Alexander–Whitney map,
shuffle, and the indicated prism identity.
-/

namespace FiniteOrderTools.Assembly
noncomputable section
open Refinement Finsupp

variable {J V A I : Type} [AddCommGroup V] [AddCommGroup A]

namespace Basis

variable (R : Basis J) (X : Complex V)

def capped (x : J →₀ V) (r : ℕ) : Prop := ∀ i, r < R.deg i → x i = 0

lemma leading {r : ℕ} {x : J →₀ V} (h : R.capped x r) (i : J) (a : r ≤ R.deg i) :
    R.diff X x i = sign _ (R.deg i) (X.d (x i)) := by
  have u : R.horizontal x i = 0 := by
    rw [horizontal,liftAddHom_apply,Finsupp.sum_apply,Finsupp.sum]
    apply Finset.sum_eq_zero
    intro j hj
    rw [row_apply]
    have e : R.a j i = 0 := by
      by_contra e
      have q := R.strict _ _ e
      exact (mem_support_iff.mp hj) (h j (by omega))
    rw [e,zero_smul]
  rw [diff,AddMonoidHom.add_apply,Finsupp.add_apply,vertical_apply,u,add_zero]

variable {p : ℕ}

def AcyclicBelow (X : Complex V) (p : ℕ) : Prop :=
  ∀ n, 0 < n → n < p → Subsingleton (X.H n)

lemma solve_one (reduced : X.chain 0 = ⊥) (low : AcyclicBelow X p)
    {r : ℕ} {x : J →₀ V} (hx : x ∈ R.grade X p) (dx : R.diff X x = 0)
    (cap : R.capped x (r+1)) (i : J) :
    ∃ v ∈ X.chain (p+1-R.deg i),
      ((R.deg i ≠ r+1 ∨ x i = 0) → v = 0) ∧
      (R.deg i = r+1 → sign _ (R.deg i) (X.d v) = x i) := by
  by_cases a : R.deg i = r+1 ∧ x i ≠ 0
  · have b : R.deg i < p := lt_of_not_ge fun k => a.2 (R.above X reduced hx i k)
    have e : X.d (x i) = 0 := by
      have t := R.leading X cap i a.1.ge
      rw [dx,Finsupp.zero_apply] at t
      rw [← sign_twice (R.deg i) (X.d (x i)),← t,map_zero]
    have u := R.positive i
    obtain ⟨w,hw,dw⟩ := X.fill _ (low (p-R.deg i) (by omega) (by omega)) (hx i) e
    refine ⟨sign _ (R.deg i) w,?_,?_,?_⟩
    · rw [show p+1-R.deg i = p-R.deg i+1 by omega]
      exact sign_mem _ hw
    · intro h
      exact (h.elim (fun l => l a.1) a.2).elim
    · intro _
      rw [sign_natural,sign_twice,dw]
  · refine ⟨0,AddSubgroup.zero_mem _,fun _ => rfl,?_⟩
    intro h
    have e : x i = 0 := by_contra fun n => a ⟨h,n⟩
    rw [e,map_zero,map_zero]

/-- The primitive produced in one layer has support contained in
the given finite support. -/
lemma one_layer (reduced : X.chain 0 = ⊥) (low : AcyclicBelow X p)
    {r : ℕ} {x : J →₀ V} (hx : x ∈ R.grade X p) (dx : R.diff X x = 0)
    (cap : R.capped x (r+1)) :
    ∃ y ∈ R.grade X (p+1), y.support ⊆ x.support ∧ R.capped (x - R.diff X y) r := by
  classical
  choose f hf zero top using R.solve_one X reduced low hx dx cap
  have supported : ∀ i, f i ≠ 0 → i ∈ x.support :=
    fun i hi => mem_support_iff.mpr fun e => hi (zero i (.inr e))
  let y := onFinset x.support f supported
  have ycap : R.capped y (r+1) := fun i hi => zero i (.inl (ne_of_gt hi))
  refine ⟨y,fun i => hf i,fun i hi => supported i (mem_support_iff.mp hi),?_⟩
  intro i hi
  rw [Finsupp.sub_apply,R.leading X ycap i hi]
  rcases (show r+1 ≤ R.deg i from hi).eq_or_lt with e|e
  · exact sub_eq_zero.mpr (top i e.symm).symm
  · rw [cap _ e,ycap _ e,map_zero,map_zero,sub_zero]

lemma fill_capped (reduced : X.chain 0 = ⊥) (low : AcyclicBelow X p)
    {r : ℕ} {x : J →₀ V} (hx : x ∈ R.grade X p) (dx : R.diff X x = 0)
    (cap : R.capped x r) :
    ∃ y ∈ R.grade X (p+1), R.diff X y = x := by
  induction r generalizing x with
  | zero =>
    refine ⟨0,AddSubgroup.zero_mem _,?_⟩
    rw [map_zero]
    exact Finsupp.ext (fun i => (cap i (R.positive i)).symm)
  | succ r ih =>
    obtain ⟨v,hv,_,b⟩ := R.one_layer X reduced low hx dx cap
    have d : R.diff X (x - R.diff X v) = 0 := by
      rw [map_sub,dx,R.square X reduced hv,sub_zero]
    obtain ⟨w,hw,dw⟩ := ih (AddSubgroup.sub_mem _ hx (R.down X reduced hv)) d b
    exact ⟨_,AddSubgroup.add_mem _ hw hv,by rw [map_add,dw,sub_add_cancel]⟩

theorem mixed (reduced : X.chain 0 = ⊥) (low : AcyclicBelow X p) :
    Subsingleton ((R.cross X reduced).H p) := by
  apply ((R.cross X reduced).vanishes p).mpr
  intro x hx
  exact R.fill_capped X reduced low hx.1 hx.2
    (show R.capped x p from fun i hi => R.above X reduced hx.1 i hi.le)

end Basis

variable {Y : Complex A} {p : ℕ}

/-- The chain-level product input. Restriction to the two axes already
includes extension by the simultaneous basepoint. -/
structure ProductTest (M : Masks Y I) (S : Set I) (p : ℕ) where
  J : Type
  R : Basis J
  V : Type
  [ab : AddCommGroup V]
  X : Complex V
  reduced : X.chain 0 = ⊥
  low : Basis.AcyclicBelow X p
  aw : ChainMap Y (R.cross X reduced)
  shuffle : ChainMap (R.cross X reduced) Y
  prism : A →+ A
  lower : A →+ A
  grade : ∀ z ∈ Y.chain p, prism z ∈ Y.chain (p+1)
  formula : ∀ z ∈ Y.chain p, z - (M.cut S).f z - (M.cut Sᶜ).f z =
    shuffle.f (aw.f z) + Y.d (prism z) + lower (Y.d z)

attribute [instance] ProductTest.ab

namespace ProductTest

variable {M : Masks Y I} {S : Set I}

theorem split (P : ProductTest M S p) (x : Y.H p) :
    (M.cut S).map p x + (M.cut Sᶜ).map p x = x := by
  obtain ⟨z,rfl⟩ := Y.cls_surj p x
  have u := P.aw.onCycles p z.property
  have e := ((P.R.cross P.X P.reduced).vanishes p).mp
    (P.R.mixed P.X P.reduced P.low) u
  have b := P.shuffle.onBounds p e
  obtain ⟨hz,dz⟩ := (Y.cycle _).mp z.property
  have v : Y.d (P.prism z) ∈ Y.bounds p := ⟨_,P.grade _ hz,rfl⟩
  rw [ChainMap.map_cls,ChainMap.map_cls,← map_add,eq_comm,Y.cls_eq]
  change z.val - ((M.cut S).f z + (M.cut Sᶜ).f z) ∈ Y.bounds p
  rw [← sub_sub,P.formula _ hz,dz,map_zero,add_zero]
  exact AddSubgroup.add_mem _ b v

theorem detect (P : ∀ S, Nonempty (ProductTest M S p)) : M.Detect p := by
  intro S z a b
  obtain ⟨t⟩ := P S
  have e := t.split z
  rw [a,b,add_zero] at e
  exact e.symm

end ProductTest

end
end FiniteOrderTools.Assembly
