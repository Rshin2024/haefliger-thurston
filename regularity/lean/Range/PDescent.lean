import Range.PFlag
import Range.PFace

/-! Coefficients and the signed identity on strict flags. -/
noncomputable section
namespace HTRange
open FiniteOrderTools.Placement.Linear

structure System (p B : ℕ) where
  D : Shape p B → Model
  Y : Model
  hB : 0 < B
  push : ∀ {s t : Shape p B}, Arrow s t → Model.Map (D s) (D t)
  push_id : ∀ (s : Shape p B) (x : (D s).A), (push (Arrow.id s)).linear x = x
  push_comp : ∀ {s t u : Shape p B} (f : Arrow s t) (g : Arrow t u) (x : (D s).A),
    (push (f.trans g)).linear x = (push g).linear ((push f).linear x)
  mixed : ∀ s, Set (D s).A
  mixed_face : ∀ {s : Shape p B} {m : ℕ} (i : Fin (m+2)) {x : (D s).A},
    x ∈ (D s).grade (m+1) → x ∈ mixed s → faceLin (D s) m i x ∈ mixed s

variable {p B : ℕ}

structure Descent (S : System p B) where
  U : ∀ {h : ℕ} (α : Flag p B h), (S.D α.first).A →+ S.Y.A
  grade : ∀ {h m : ℕ} (α : Flag p B h) {x : (S.D α.first).A},
    0 < m → m+h ≤ p+1 → x ∈ (S.D α.first).grade m → U α x ∈ S.Y.grade (m+h)
  d_point : ∀ {m : ℕ} (α : Flag p B 0) {x : (S.D α.first).A},
    0 < m → m ≤ p+1 → x ∈ (S.D α.first).grade m →
    S.Y.d (U α x) = U α ((S.D α.first).d x)
  d_flag : ∀ {h m : ℕ} (α : Flag p B (h+1)) {x : (S.D α.first).A},
    0 < m → m+(h+1) ≤ p+1 → x ∈ (S.D α.first).grade m →
    S.Y.d (U α x) =
      (∑ j : Fin (h+2), (-1:ℤ)^j.val • U (α.face j) ((S.push (α.front j)).linear x)) +
      (-1:ℤ)^(h+1) • U α ((S.D α.first).d x)
  vanish : ∀ {h m : ℕ} (α : Flag p B h) {x : (S.D α.first).A},
    0 < m → m+h ≤ p → x ∈ (S.D α.first).grade m → x ∈ S.mixed α.first → U α x = 0

end HTRange
