import Range.TJoin
noncomputable section
namespace HTRange

structure Flag (p B h : ℕ) where
  obj : Fin (h+1) → Shape p B
  arrow : ∀ i j, i ≤ j → Arrow (obj i) (obj j)
  refl : ∀ i, arrow i i le_rfl = Arrow.id (obj i)
  comp : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
    (arrow i j hij).trans (arrow j k hjk) = arrow i k (hij.trans hjk)
  strict : ∀ i j, i < j → (obj j).dim < (obj i).dim

namespace Flag
variable {p B h k : ℕ}
abbrev first (α : Flag p B h) := α.obj 0
abbrev last (α : Flag p B h) := α.obj (Fin.last h)

def dim (α : Flag p B h) (i : Fin (h+1)) : Fin (p+2) :=
  ⟨(α.obj i).dim,Nat.lt_succ_of_le (α.obj i).le⟩

def restrict (α : Flag p B h) (f : Fin (k+1) ↪o Fin (h+1)) : Flag p B k where
  obj i := α.obj (f i)
  arrow i j e := α.arrow (f i) (f j) (f.monotone e)
  refl i := α.refl (f i)
  comp i j l e d := α.comp (f i) (f j) (f l) (f.monotone e) (f.monotone d)
  strict i j e := α.strict (f i) (f j) (f.strictMono e)

def initial (α : Flag p B h) (f : Fin (k+1) ↪o Fin (h+1)) :
    Arrow α.first (α.restrict f).first :=
  α.arrow 0 (f 0) (Fin.zero_le _)

def face (α : Flag p B (h+1)) (i : Fin (h+2)) : Flag p B h :=
  α.restrict i.succAboveOrderEmb

def front (α : Flag p B (h+1)) (i : Fin (h+2)) : Arrow α.first (α.face i).first :=
  α.initial i.succAboveOrderEmb

def point (s : Shape p B) : Flag p B 0 where
  obj _ := s
  arrow _ _ _ := Arrow.id s
  refl _ := rfl
  comp _ _ _ _ _ := by simp [Arrow.trans,Arrow.id]
  strict i j h := by omega

end Flag
end HTRange
