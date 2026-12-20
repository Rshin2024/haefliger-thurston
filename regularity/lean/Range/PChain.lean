import Range.PFlagLaws
import Range.TArrow
import Range.TFacetLaws

/-! A flag viewed from a fixed source. The initial coefficient model stays
fixed under deletion and under adjoining facets. -/
noncomputable section
namespace HTRange
variable {p B : ℕ}

structure Walk (s : Shape p B) (h : ℕ) extends Flag p B h where
  via : ∀ i, Arrow s (obj i)
  commute : ∀ i j (e : i ≤ j), (via i).trans (arrow i j e) = via j

namespace Walk
variable {h : ℕ} {s t : Shape p B}

abbrev last (α : Walk s h) := α.toFlag.last
abbrev first (α : Walk s h) := α.toFlag.first

@[ext] theorem ext {α β : Walk s h}
    (ho : ∀ i, α.obj i = β.obj i)
    (ha : ∀ i j (e : i ≤ j), HEq (α.arrow i j e) (β.arrow i j e))
    (hv : ∀ i, HEq (α.via i) (β.via i)) : α = β := by
  cases α with
  | mk A a _ =>
    cases β with
    | mk C c _ =>
      have h : A = C := Flag.ext ho ha
      subst C
      have e : a = c := funext fun i => eq_of_heq (hv i)
      subst c
      rfl

def cut (α : Walk s (h+1)) (i : Fin (h+2)) : Walk s h where
  toFlag := α.toFlag.face i
  via j := α.via (i.succAbove j)
  commute _ _ e := α.commute _ _ (i.succAboveOrderEmb.monotone e)

def pre (α : Walk s h) (f : Arrow t s) : Walk t h where
  toFlag := α.toFlag
  via i := f.trans (α.via i)
  commute i j e := by rw [Arrow.trans_assoc, α.commute i j e]

def start (s : Shape p B) : Walk s 0 where
  toFlag := Flag.point s
  via _ := Arrow.id s
  commute _ _ _ := Arrow.id_trans _

end Walk
end HTRange
