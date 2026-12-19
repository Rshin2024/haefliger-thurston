import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel

/-!
# Integral diagram chases for the refinement of a DG module

The abelian groups here are direct sums over chain degrees. A subgroup can
cut out one degree, a filtration step or a selection of coefficients.
All differentials have homological convention. We do not assume that
solutions of cycle equations are additive in their inputs.

Sections 7 and 8 of the manuscript use different signs and orderings for
mapping cones. Both are treated below. The filtered argument uses maps
on the associated layers, without assuming a contraction of the full cone.
-/

namespace HaefligerThurston.Refinement

variable {A B C R : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup R]

structure Differential (C : Type) [AddCommGroup C] where
  d : C →+ C
  sq : ∀ z, d (d z) = 0

structure Comparison (b : Differential B) (a : Differential A) where
  f : B →+ A
  commute : ∀ z, a.d (f z) = f (b.d z)

variable {a : Differential A} {b : Differential B} {c : Differential C}

/-- Cycle filling with separate restrictions on inputs and outputs. -/
def Fills (c : Differential C) (P Q : AddSubgroup C) : Prop :=
  ∀ z ∈ P, c.d z = 0 → ∃ w ∈ Q, c.d w = z

/-- The cone convention of §8. An element is in degrees (l, l+1). -/
def Comparison.cone (φ : Comparison b a) : Differential (B × A) where
  d := (b.d.comp (AddMonoidHom.fst B A)).prod
    ((φ.f.comp (AddMonoidHom.fst B A)) - a.d.comp (AddMonoidHom.snd B A))
  sq z := by
    change (b.d (b.d z.1), φ.f (b.d z.1) - a.d (φ.f z.1 - a.d z.2)) = (0, 0)
    rw [b.sq, map_sub, φ.commute, a.sq, sub_zero, sub_self]

lemma Comparison.cone_apply (φ : Comparison b a) (x : B) (y : A) :
    φ.cone.d (x, y) = (b.d x, φ.f x - a.d y) := rfl

lemma Comparison.cone_cycle (φ : Comparison b a) (x : B) (y : A) :
    φ.cone.d (x, y) = 0 ↔ b.d x = 0 ∧ φ.f x = a.d y := by
  rw [φ.cone_apply, Prod.mk_eq_zero, sub_eq_zero]

lemma Comparison.solve (φ : Comparison b a)
    {P U : AddSubgroup B} {Q V : AddSubgroup A}
    (fill : Fills φ.cone (P.prod Q) (U.prod V))
    {x : B} {y : A} (hx : x ∈ P) (hy : y ∈ Q)
    (cx : b.d x = 0) (cy : φ.f x = a.d y) :
    ∃ u ∈ U, ∃ v ∈ V, b.d u = x ∧ φ.f u - a.d v = y := by
  obtain ⟨⟨u,v⟩, h, eq⟩ := fill (x,y) ⟨hx,hy⟩ ((φ.cone_cycle x y).mpr ⟨cx,cy⟩)
  exact ⟨u, h.1, v, h.2, congrArg Prod.fst eq, congrArg Prod.snd eq⟩

/-! ## Associated layers and descending filtration -/

/-- Projection to one layer and insertion of a local solution. Only
the two indicated chain degrees need to intertwine differentials.
The outgoing boundary has to stay in the current filtration step. -/
structure LayerData (c : Differential C) (δ : Differential R)
    (small big out : AddSubgroup C) (P Q : AddSubgroup R) where
  project : C →+ R
  insert : R →+ C
  top : ∀ z ∈ big, project z ∈ P
  lower : ∀ z ∈ big, project z = 0 → z ∈ small
  chain : ∀ z ∈ big, δ.d (project z) = project (c.d z)
  allowed : ∀ v ∈ Q, insert v ∈ out
  stable : ∀ v ∈ Q, c.d (insert v) ∈ big
  graded : ∀ v ∈ Q, project (c.d (insert v)) = δ.d v

/-- Different layers may have different coefficient groups. -/
inductive Layer (c : Differential C) (small big out : AddSubgroup C) : Prop
  | via {R : Type} [AddCommGroup R] {δ : Differential R} {P Q : AddSubgroup R}
      (data : LayerData c δ small big out P Q) (localFill : Fills δ P Q)

theorem Layer.reduce {small big out : AddSubgroup C} (L : Layer c small big out)
    {z : C} (hz : z ∈ big) (dz : c.d z = 0) :
    ∃ u ∈ out, z - c.d u ∈ small ∧ c.d (z - c.d u) = 0 := by
  obtain ⟨D, fill⟩ := L
  obtain ⟨v,hv,eq⟩ := fill _ (D.top z hz) (by rw [D.chain z hz, dz, map_zero])
  refine ⟨D.insert v, D.allowed v hv, ?_, ?_⟩
  · apply D.lower _ (big.sub_mem hz (D.stable v hv))
    rw [map_sub, D.graded v hv, eq, sub_self]
  · rw [map_sub, dz, c.sq, sub_zero]

/-- No splitting compatible with the full differential is required. -/
theorem fill_filtration (F : ℕ → AddSubgroup C) (out : AddSubgroup C)
    (zero : F 0 = ⊥) (m : ℕ)
    (step : ∀ k < m, Layer c (F k) (F (k+1)) out) : Fills c (F m) out := by
  induction m with
  | zero =>
    intro z hz _
    rw [zero, AddSubgroup.mem_bot] at hz
    exact ⟨0, out.zero_mem, (map_zero c.d).trans hz.symm⟩
  | succ m ih =>
    intro z hz dz
    obtain ⟨u,hu,hr,dr⟩ := (step m (Nat.lt_succ_self m)).reduce hz dz
    obtain ⟨v,hv,dv⟩ := ih (fun k h => step k (Nat.lt_succ_of_lt h)) _ hr dr
    exact ⟨u+v, out.add_mem hu hv, by rw [map_add, dv]; abel⟩

/-- A filtration indexed by upper bounds on nonnegative basis degrees,
with a separate empty step at the bottom. -/
def below (F : ℕ → AddSubgroup C) : ℕ → AddSubgroup C
  | 0 => ⊥
  | k+1 => F k

theorem fill_through (F : ℕ → AddSubgroup C) (out : AddSubgroup C) (m : ℕ)
    (step : ∀ k ≤ m, Layer c (below F k) (F k) out) : Fills c (F m) out :=
  fill_filtration (c := c) (below F) out rfl (m+1) (fun k hk => step k (Nat.le_of_lt_succ hk))

/-! ## The shift sign and the augmented local cone -/

/-- Multiplication by (-1)^k, defined recursively to make the sign flip explicit. -/
def sign (C : Type) [AddCommGroup C] : ℕ → (C →+ C)
  | 0 => AddMonoidHom.id C
  | k+1 => -sign C k

@[simp] lemma sign_zero (z : C) : sign C 0 z = z := rfl

@[simp] lemma sign_succ (k : ℕ) (z : C) : sign C (k+1) z = -sign C k z := rfl

lemma sign_natural (k : ℕ) (f : C →+ A) (z : C) :
    f (sign C k z) = sign A k (f z) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sign_succ, map_neg, ih, sign_succ]

@[simp] lemma sign_twice (k : ℕ) (z : C) : sign C k (sign C k z) = z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sign_succ, sign_succ, map_neg, neg_neg, ih]

lemma sign_mem (k : ℕ) {z : C} {P : AddSubgroup C} (hz : z ∈ P) : sign C k z ∈ P := by
  induction k with
  | zero => exact hz
  | succ k ih => exact P.neg_mem ih

def Differential.shift (c : Differential C) (k : ℕ) : Differential C where
  d := (sign C k).comp c.d
  sq z := by
    simp only [AddMonoidHom.comp_apply, sign_natural k c.d, c.sq, map_zero]

def Comparison.shift (φ : Comparison b a) (k : ℕ) :
    Comparison (b.shift k) (a.shift k) where
  f := φ.f
  commute z := by
    change sign A k (a.d (φ.f z)) = φ.f (sign B k (b.d z))
    rw [φ.commute, sign_natural]

structure Augmentation (a : Differential A) (R : Type) [AddCommGroup R] where
  eps : A →+ R
  unit : R →+ A
  kills : ∀ z, eps (a.d z) = 0
  closed : ∀ r, a.d (unit r) = 0
  section_eq : ∀ r, eps (unit r) = r

def Augmentation.Fills (α : Augmentation a R) (P Q : AddSubgroup A) : Prop :=
  ∀ z ∈ P, a.d z = 0 → α.eps z = 0 → ∃ w ∈ Q, a.d w = z

/-- The same construction handles l = -1 and l = 0. First solve in B.
Correct the augmentation of this primitive using the zero generator.
Then solve in A. Both coefficient differentials acquire the shift sign,
while the comparison remains unsigned. -/
theorem local_cone (φ : Comparison b a) (k : ℕ)
    (β : Augmentation b R) (α : Augmentation a R)
    (aug : ∀ u, α.eps (φ.f u) = β.eps u)
    {P U : AddSubgroup B} {Q V : AddSubgroup A}
    (fb : β.Fills P U) (fa : α.Fills Q V)
    (comp : ∀ u ∈ U, φ.f u ∈ Q)
    (lift : ∀ y ∈ Q, β.unit (α.eps y) ∈ U) :
    Fills (φ.shift k).cone (P.prod Q) (U.prod V) := by
  rintro ⟨x,y⟩ h hcycle
  obtain ⟨cx,cy⟩ := ((φ.shift k).cone_cycle x y).mp hcycle
  change sign B k (b.d x) = 0 at cx
  change φ.f x = sign A k (a.d y) at cy
  have dx : b.d x = 0 := by
    rw [← sign_twice k (b.d x), cx, map_zero]
  have ex : β.eps x = 0 := by
    rw [← aug x, cy, sign_natural, α.kills, map_zero]
  obtain ⟨u₀,hu₀,du₀⟩ := fb x h.1 dx ex
  let u₁ := sign B k u₀
  have hu₁ : u₁ ∈ U := sign_mem k hu₀
  let u := u₁ + β.unit (α.eps (y - φ.f u₁))
  have hu : u ∈ U := U.add_mem hu₁ (lift _ (Q.sub_mem h.2 (comp _ hu₁)))
  have du : b.d u = sign B k x := by
    dsimp only [u,u₁]
    rw [map_add, β.closed, add_zero, sign_natural, du₀]
  have err : a.d (φ.f u - y) = 0 := by
    rw [map_sub, φ.commute, du, sign_natural, cy, sign_twice, sub_self]
  have aug_err : α.eps (φ.f u - y) = 0 := by
    rw [map_sub, aug]
    dsimp only [u]
    rw [map_add, β.section_eq, map_sub, aug]
    abel
  obtain ⟨v,hv,dv⟩ := fa _ (Q.sub_mem (comp _ hu) h.2) err aug_err
  refine ⟨(u,sign A k v), ⟨hu,sign_mem k hv⟩, ?_⟩
  change (sign B k (b.d u), φ.f u - sign A k (a.d (sign A k v))) = (x,y)
  rw [du, sign_twice, sign_natural k a.d, sign_twice, dv, sub_sub_cancel]

/-! ## Changing a differential and comparison simultaneously -/

/-- The right side of the two equations for a new generator, before any
correction. The tentative differential z already lives in the defined
part of the new complex. -/
lemma basis_obstruction (φ : Comparison b a) (z : B) (θ : A) :
    φ.cone.d (-b.d z, a.d θ - φ.f z) = 0 := by
  rw [φ.cone_cycle, map_neg, b.sq, neg_zero, map_neg, map_sub, a.sq, φ.commute, zero_sub]
  exact ⟨rfl,rfl⟩

theorem correct_basis (φ : Comparison b a)
    {P U : AddSubgroup B} {Q V : AddSubgroup A}
    (fill : Fills φ.cone (P.prod Q) (U.prod V))
    (z : B) (θ : A) (low₁ : b.d z ∈ P) (low₂ : a.d θ - φ.f z ∈ Q) :
    ∃ x ∈ U, ∃ y ∈ V, b.d (z+x) = 0 ∧ a.d (θ+y) = φ.f (z+x) := by
  have cycle := (φ.cone_cycle _ _).mp (basis_obstruction φ z θ)
  obtain ⟨x,hx,y,hy,dx,eq⟩ := φ.solve fill (P.neg_mem low₁) low₂ cycle.1 cycle.2
  refine ⟨x,hx,y,hy,?_,?_⟩
  · rw [map_add, dx, add_neg_cancel]
  · rw [map_add, map_add, sub_eq_iff_eq_add.mp eq]
    abel

/-! ## Section 7: lifting through a kernel and the other cone convention -/

/-- A graded lift corrected by a primitive in the kernel. -/
theorem correct_lift (π : Comparison b a)
    (fill : Fills b π.f.ker π.f.ker)
    (x : B) (hx : a.d (π.f x) = 0) :
    ∃ y, π.f y = π.f x ∧ b.d y = 0 := by
  obtain ⟨u,hu,eq⟩ := fill (b.d x) (by
    rw [AddMonoidHom.mem_ker, ← π.commute, hx]) (b.sq x)
  rw [AddMonoidHom.mem_ker] at hu
  exact ⟨x-u, by rw [map_sub, hu, sub_zero], by rw [map_sub, eq, sub_self]⟩

theorem push_fill (π : Comparison b a) (sectionMap : A → B)
    (section_eq : ∀ y, π.f (sectionMap y) = y)
    (kernel : Fills b π.f.ker π.f.ker)
    (x : A) (dx : a.d x = 0)
    (upstairs : ∀ y, π.f y = x → b.d y = 0 → ∃ u, b.d u = y) :
    ∃ v, a.d v = x := by
  obtain ⟨y,hy,dy⟩ := correct_lift π kernel (sectionMap x) (by rw [section_eq, dx])
  rw [section_eq] at hy
  obtain ⟨u,du⟩ := upstairs y hy dy
  exact ⟨π.f u, by rw [π.commute, du, hy]⟩

/-- The cone convention for the comparison with bisimplicial action chains. -/
def Comparison.actionCone (ι : Comparison b a) : Differential (A × B) where
  d := ((a.d.comp (AddMonoidHom.fst A B)) + ι.f.comp (AddMonoidHom.snd A B)).prod
    (-(b.d.comp (AddMonoidHom.snd A B)))
  sq z := by
    change (a.d (a.d z.1 + ι.f z.2) + ι.f (-b.d z.2), -b.d (-b.d z.2)) = (0, 0)
    rw [map_add, a.sq, ι.commute, zero_add, map_neg, add_neg_cancel,
      map_neg, b.sq, neg_zero, neg_zero]

/-- Transfer acyclicity of a projection kernel across a comparison.
The section is just a function. In particular its differential need
not commute with it. The correction has a plus sign. -/
theorem transfer_kernel (ι : Comparison b a) (π : Comparison b c)
    (ρ : Comparison a c) (square : ∀ x, ρ.f (ι.f x) = π.f x)
    (sectionMap : C → B) (section_eq : ∀ z, π.f (sectionMap z) = z)
    (target : Fills a ρ.f.ker ρ.f.ker)
    (cone : Fills ι.actionCone ⊤ ⊤) : Fills b π.f.ker π.f.ker := by
  intro x hx dx
  obtain ⟨y,hy,dy⟩ := target (ι.f x) (by
    rw [AddMonoidHom.mem_ker, square]
    exact hx) (by rw [ι.commute, dx, map_zero])
  have cyc : ι.actionCone.d (y,-x) = 0 := by
    change (a.d y + ι.f (-x), -b.d (-x)) = (0,0)
    rw [dy,map_neg,add_neg_cancel,map_neg,dx,neg_zero,neg_zero]
  obtain ⟨⟨v,w⟩,_,eq⟩ := cone _ (AddSubgroup.mem_top _) cyc
  change (a.d v + ι.f w, -b.d w) = (y,-x) at eq
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj eq
  rw [AddMonoidHom.mem_ker] at hy
  have h := congrArg ρ.f h₁
  rw [map_add, square, ← ρ.commute, hy] at h
  refine ⟨w + b.d (sectionMap (ρ.f v)), ?_, ?_⟩
  · rw [AddMonoidHom.mem_ker, map_add, ← π.commute, section_eq, add_comm, h]
  · rw [map_add, b.sq, add_zero, neg_inj.mp h₂]

end HaefligerThurston.Refinement
