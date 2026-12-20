import Range.Base

/-! # Based marked labels and the exterior equivalence relation -/
noncomputable section
namespace HTRange
open FiniteTransport Equiv

variable {n r k : ℕ} {M : Marks} {U : Set (E n)}

def moved (g : XObj n r U k) {b : ℕ} (u : Fin b → XObj n r U k) : Set (E n) :=
  {x | ∃ (l : Fin b) (s : Δ k), (u l).val.val s x ≠ g.val.val s x}

structure YObj (n r : ℕ) (M : Marks) (U : Set (E n)) (k : ℕ) where
  base : XObj n r U k
  entry : ∀ i : M.B, Fin (M.len i) → XObj n r U k
  disjoint : Pairwise (fun i j => Disjoint (moved base (entry i)) (moved base (entry j)))

namespace YObj

def active (x : YObj n r M U k) (i : M.B) : Set (E n) := moved x.base (x.entry i)

def allActive (x : YObj n r M U k) : Set (E n) := {a | ∃ i, a ∈ x.active i}

def w (x : YObj n r M U k) (i : M.B) (l : Fin (M.len i)) (s : Δ k) : Perm (E n) :=
  (x.base.val.val s)⁻¹ * (x.entry i l).val.val s

def Same (x y : YObj n r M U k) : Prop :=
  (∀ i l s, x.w i l s = y.w i l s) ∧
  ∀ s, Set.EqOn (x.base.val.val s) (y.base.val.val s) x.allActive

@[ext] theorem ext {x y : YObj n r M U k} (h : x.base = y.base)
    (he : ∀ i l, x.entry i l = y.entry i l) : x = y := by
  cases x; cases y
  cases h
  cases funext (fun i => funext (he i))
  rfl

theorem w_apply (x : YObj n r M U k) (i : M.B) (l : Fin (M.len i))
    (s : Δ k) (a : E n) : x.base.val.val s (x.w i l s a) = (x.entry i l).val.val s a :=
  (x.base.val.val s).apply_symm_apply _

theorem mem_active (x : YObj n r M U k) (i : M.B) (a : E n) :
    a ∈ x.active i ↔ ∃ (l : Fin (M.len i)) (s : Δ k), x.w i l s a ≠ a := by
  change (∃ l s, (x.entry i l).val.val s a ≠ x.base.val.val s a) ↔ _
  apply exists_congr
  intro l
  apply exists_congr
  intro s
  rw [← w_apply, (x.base.val.val s).injective.ne_iff]

theorem Same.active_eq {x y : YObj n r M U k} (h : Same x y) (i : M.B) :
    x.active i = y.active i := by
  ext a
  simp only [mem_active,h.1]

theorem Same.allActive_eq {x y : YObj n r M U k} (h : Same x y) :
    x.allActive = y.allActive := by
  ext a
  simp only [allActive,Set.mem_ofPred_eq,h.active_eq]

theorem Same.refl (x : YObj n r M U k) : Same x x :=
  ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩

theorem Same.symm {x y : YObj n r M U k} (h : Same x y) : Same y x :=
  ⟨fun i l s => (h.1 i l s).symm,fun s => by rw [←h.allActive_eq]; exact (h.2 s).symm⟩

theorem Same.trans {x y z : YObj n r M U k} (h : Same x y) (g : Same y z) : Same x z :=
  ⟨fun i l s => (h.1 i l s).trans (g.1 i l s),fun s =>
    (h.2 s).trans (by rw [h.allActive_eq]; exact g.2 s)⟩

end YObj

def markedSetoid (n r : ℕ) (M : Marks) (U : Set (E n)) (k : ℕ) :
    Setoid (YObj n r M U k) where
  r := YObj.Same
  iseqv := ⟨YObj.Same.refl,YObj.Same.symm,YObj.Same.trans⟩

abbrev ZObj (n r : ℕ) (M : Marks) (U : Set (E n)) (k : ℕ) :=
  Quotient (markedSetoid n r M U k)

def YObj.cls (x : YObj n r M U k) : ZObj n r M U k := Quotient.mk _ x

theorem YObj.cls_eq {x y : YObj n r M U k} :
    x.cls = y.cls ↔ x.Same y := Quotient.eq

end HTRange
