import TransportCore.AssemblyTrace

/-!
# Gluing the placements of single strips

The presentation concerns only the vertical complex, before placement.
Generators come from compact support in one strip, and relations are
those internal to a strip plus the given overlap identifications.
No placement homomorphism on the relative complex is an input.
-/

namespace FiniteOrderTools.Assembly
noncomputable section

open FreeAbelianGroup

variable {I A B D G U V : Type} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup G] [AddCommGroup U] [AddCommGroup V]

lemma agree_on_generators {K : Type} (g : K → A) (hg : Function.Surjective (lift g))
    (a b : A →+ B) (h : ∀ k, a (g k) = b (g k)) (x : A) : a x = b x := by
  obtain ⟨w,rfl⟩ := hg x
  induction w using FreeAbelianGroup.induction_on with
  | zero => simp
  | of u => rw [lift_apply_of,h]
  | neg _ ih => rw [map_neg,map_neg,map_neg,ih]
  | add _ _ ix iy => rw [map_add,map_add,map_add,ix,iy]

structure Strips (L : Slots I G V) (D B U : Type) [AddCommGroup B] [AddCommGroup U] where
  strip : D → Slots I B U
  into : ∀ d, ChainMap (strip d).X L.X
  natural : ∀ d S n, ∀ z ∈ (strip d).X.chain n,
    (L.mask.cut S).f ((into d).f z) = (into d).f (((strip d).mask.cut S).f z)

variable {L : Slots I G V} {Y : Complex A} {p : ℕ}

namespace Strips

variable (C : Strips L D B U) (p : ℕ)

abbrev Tag := Σ d, (C.strip d).X.H p

def image (k : C.Tag p) := (C.into k.1).map p k.2

def present : FreeAbelianGroup (C.Tag p) →+ L.X.H p := lift (C.image p)

def Generates := Function.Surjective (C.present p)

lemma cut (d : D) (S : Set I) (z : (C.strip d).X.H p) :
    (L.mask.cut S).map p ((C.into d).map p z) =
    (C.into d).map p (((C.strip d).mask.cut S).map p z) := by
  obtain ⟨x,rfl⟩ := (C.strip d).X.cls_surj p z
  simp only [ChainMap.map_cls]
  exact congrArg (L.X.cls p) (Subtype.ext (C.natural d S p _ x.property.1))

/-- Binary detection transfers from compact strips to the relative
complex. In particular it need not be postulated for the latter. -/
theorem detect (full : C.Generates p) (compact : ∀ d, (C.strip d).mask.Detect p) :
    L.mask.Detect p := by
  intro S z h k
  have eq : ((L.mask.cut S).map p + (L.mask.cut Sᶜ).map p) z = AddMonoidHom.id _ z := by
    apply agree_on_generators (C.image p) full
    rintro ⟨d,y⟩
    change (L.mask.cut S).map p ((C.into d).map p y) +
      (L.mask.cut Sᶜ).map p ((C.into d).map p y) = (C.into d).map p y
    rw [C.cut,C.cut,← map_add,(C.strip d).mask.binary p (compact d)]
  rw [AddMonoidHom.add_apply,h,k,zero_add,AddMonoidHom.id_apply] at eq
  exact eq.symm

inductive Relation (overlap : C.Tag p → C.Tag p → Prop) :
    FreeAbelianGroup (C.Tag p) → Prop
  | sum (d : D) (x y : (C.strip d).X.H p) :
      Relation overlap (of ⟨d,x+y⟩ - of ⟨d,x⟩ - of ⟨d,y⟩)
  | pair (x y) (h : overlap x y) : Relation overlap (of x - of y)

def Complete (overlap : C.Tag p → C.Tag p → Prop) :=
  (C.present p).ker ≤ AddSubgroup.closure {w | C.Relation p overlap w}

end Strips

/-- For each overlap use actual representatives, packed on the two
domains. Geometric operations are certified before the quotient by
target boundaries is taken. -/
structure Placement (C : Strips L D B U) (Y : Complex A) (p : ℕ) where
  onto : C.Generates p
  pack : ∀ d, Packing (C.strip d) Y p
  overlap : C.Tag p → C.Tag p → Prop
  exactness : C.Complete p overlap
  change : ∀ x y, overlap x y →
    ∃ u : (pack x.1).region.C.cycles p, ∃ v : (pack y.1).region.C.cycles p,
      (pack x.1).region.incl.map p ((pack x.1).region.C.cls p u) = x.2 ∧
      (pack y.1).region.incl.map p ((pack y.1).region.C.cls p v) = y.2 ∧
      Move Y p ((pack x.1).pack.cyc p u) ((pack y.1).pack.cyc p v)

namespace Placement

variable {C : Strips L D B U} (P : Placement C Y p)

def here (d : D) : (C.strip d).X.H p →+ Y.H p :=
  (P.pack d).value.comp ((C.strip d).project.map p)

lemma ready (d : D) (z : (P.pack d).region.C.cycles p) :
    P.here d ((P.pack d).region.incl.map p ((P.pack d).region.C.cls p z)) =
    Y.cls p ((P.pack d).pack.cyc p z) :=
  (P.pack d).fitting_cycle z

lemma overlap_eq {x y} (h : P.overlap x y) : P.here x.1 x.2 = P.here y.1 y.2 := by
  obtain ⟨u,v,hu,hv,m⟩ := P.change x y h
  rw [← hu,← hv,P.ready,P.ready]
  exact m.equal

def read : FreeAbelianGroup (C.Tag p) →+ Y.H p :=
  lift (fun x : C.Tag p => P.here x.1 x.2)

lemma ker : (C.present p).ker ≤ P.read.ker := by
  apply le_trans P.exactness
  apply (AddSubgroup.closure_le _).mpr
  intro w hw
  rw [SetLike.mem_coe,AddMonoidHom.mem_ker]
  cases hw with
  | sum d x y =>
    simp only [read,map_sub,lift_apply_of,map_add]
    abel
  | pair x y h => rw [read,map_sub,lift_apply_of,lift_apply_of,P.overlap_eq h,sub_self]

def simultaneous : L.X.H p →+ Y.H p :=
  (C.present p).liftOfSurjective P.onto ⟨P.read,P.ker⟩

lemma simultaneous_on (x : C.Tag p) :
    P.simultaneous (C.image p x) = P.here x.1 x.2 := by
  have e : C.present p (of x) = C.image p x := lift_apply_of _ _
  rw [← e]
  exact ((C.present p).liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv P.onto)
    ⟨P.read,P.ker⟩ (of x)).trans (lift_apply_of _ _)

include P in
lemma detect : L.mask.Detect p := C.detect p P.onto (fun d => (P.pack d).product)

/-- The common homomorphism is on true homology of the bounded array
complex. It is uniquely prescribed by its restrictions to the strips. -/
def value : L.Q.H p →+ Y.H p :=
  P.simultaneous.comp (L.comparison p P.detect).symm.toAddMonoidHom

lemma on_simultaneous (x : L.X.H p) : P.value (L.project.map p x) = P.simultaneous x := by
  change P.simultaneous ((L.comparison p P.detect).symm ((L.comparison p P.detect) x)) = _
  rw [AddEquiv.symm_apply_apply]

lemma on_strip (x : C.Tag p) :
    P.value (L.project.map p (C.image p x)) = P.here x.1 x.2 := by
  rw [P.on_simultaneous,P.simultaneous_on]

lemma unique (g : L.Q.H p →+ Y.H p)
    (h : ∀ x : C.Tag p, g (L.project.map p (C.image p x)) = P.here x.1 x.2) :
    g = P.value := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨w,rfl⟩ := L.project_surjective p x
  exact agree_on_generators (C.image p) P.onto (g.comp (L.project.map p))
    (P.value.comp (L.project.map p)) (fun i => (h i).trans (P.on_strip i).symm) w

/-- Present an endpoint as a finite sum of actual packed strip cycles.
The equalities at the source are in the vertical complex. At the target
we retain chain representatives. -/
inductive Represents : L.Q.H p → Y.cycles p → Prop
  | zero : Represents 0 0
  | strip (d : D) (z : (P.pack d).region.C.cycles p) :
      Represents
        (L.project.map p ((C.into d).map p
          ((P.pack d).region.incl.map p ((P.pack d).region.C.cls p z))))
        ((P.pack d).pack.cyc p z)
  | add {a b x y} (r : Represents a x) (s : Represents b y) : Represents (a+b) (x+y)
  | neg {a x} (r : Represents a x) : Represents (-a) (-x)

variable {P : Placement C Y p}

lemma Represents.eval {a : L.Q.H p} {x : Y.cycles p} (r : P.Represents a x) :
    P.value a = Y.cls p x := by
  induction r with
  | zero => rw [map_zero,map_zero]
  | strip d z =>
    exact (P.on_strip ⟨d,_⟩).trans (P.ready d z)
  | add _ _ ix iy => rw [map_add,map_add,ix,iy]
  | neg _ ix => rw [map_neg,map_neg,ix]

theorem represents_all (P : Placement C Y p) (a : L.Q.H p) :
    ∃ x : Y.cycles p, P.Represents a x := by
  obtain ⟨w,rfl⟩ := L.project_surjective p a
  obtain ⟨u,rfl⟩ := P.onto w
  induction u using FreeAbelianGroup.induction_on with
  | zero =>
    rw [map_zero,map_zero]
    exact ⟨0,.zero⟩
  | of k =>
    obtain ⟨d,w⟩ := k
    obtain ⟨t,rfl⟩ := (P.pack d).region.onto (P.pack d).repair w
    obtain ⟨z,rfl⟩ := (P.pack d).region.C.cls_surj p t
    rw [Strips.present,lift_apply_of]
    exact ⟨_,.strip d z⟩
  | neg _ ih =>
    obtain ⟨x,hx⟩ := ih
    rw [map_neg,map_neg]
    exact ⟨_,.neg hx⟩
  | add _ _ ix iy =>
    obtain ⟨x,hx⟩ := ix
    obtain ⟨y,hy⟩ := iy
    rw [map_add,map_add]
    exact ⟨_,.add hx hy⟩

end Placement

end
end FiniteOrderTools.Assembly
