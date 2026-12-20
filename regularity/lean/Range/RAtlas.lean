import Range.RCorrect
import Range.RDiamond
import Range.RRead

/-! Data on the small native words, with compact source models and
local target models. The inclusion into the ambient model only has to
agree with the reverse map after erasing the unused child regions. -/
noncomputable section
namespace HTRange.R
open FiniteOrderTools.Placement.Linear

variable {p B : ℕ} {ρ : ℝ} {S : System p B}

structure Atlas (S : System p B) (ρ : ℝ) where
  atoms : Shape p B → Type
  P : ∀ s, Cuts (S.D s) (atoms s)
  mixed : ∀ s x, x ∈ S.mixed s ↔ (P s).Mixed x
  push_mixed : ∀ {s t} (a : Arrow s t) {m} {x}, x ∈ (S.D s).grade m →
    (P s).Mixed x → (P t).Mixed ((S.push a).linear x)
  image : ∀ {s t}, Arrow s t → Set (atoms s) → Set (atoms t)
  push_keep : ∀ {s t} (a : Arrow s t) (u : Set (atoms s)) {m} {x},
    x ∈ (S.D s).grade m →
    (S.push a).linear (((P s).keep u).linear x) =
      ((P t).keep (image a u)).linear ((S.push a).linear x)
  L : ∀ {k}, SmallCell p B ρ k → Model
  Q : ∀ {k} (c : SmallCell p B ρ k), Cuts (L c) (atoms c.first)
  T : ∀ {k} (c : SmallCell p B ρ k), Contract (Q c) p
  G : ∀ {k m} (c : SmallCell p B ρ k) (e : Fin (m+1) ↪o Fin (k+1)),
    Model.Map (L (c.sub e)) (L c)
  Gcomp : ∀ {k m l} (c : SmallCell p B ρ k) (e : Fin (m+1) ↪o Fin (k+1))
    (f : Fin (l+1) ↪o Fin (m+1)),
    HEq ((G c e).comp (G (c.sub e) f)).linear (G c (f.trans e)).linear
  Gkeep : ∀ {k m} (c : SmallCell p B ρ k) (e : Fin (m+1) ↪o Fin (k+1))
    (s : Set (atoms c.first)) (x : (L (c.sub e)).A),
    ((Q c).keep s).linear ((G c e).linear x) =
      (G c e).linear (((Q (c.sub e)).keep (image (c.arrow e) s)).linear x)
  J : ∀ {k} (c : SmallCell p B ρ k), Model.Map (L c) S.Y
  read : ∀ {k m} (c : SmallCell p B ρ k) (e : Fin (m+1) ↪o Fin (k+1))
    (x : (L (c.sub e)).A),
    (J c).linear ((G c e).linear x) =
      (J (c.sub e)).linear (((Q (c.sub e)).keep (image (c.arrow e) Set.univ)).linear x)

namespace Atlas
variable (D : Atlas S ρ) {k m l : ℕ}

private theorem push_heq {s t u : Shape p B} {a : Arrow s t} {b : Arrow s u}
    (eq : t = u) (h : HEq a b) :
    HEq (S.push a).linear (S.push b).linear := by
  subst u
  rw [eq_of_heq h]

private theorem Fcomp (S : System p B) (c : SmallCell p B ρ k)
    (e : Fin (m+1) ↪o Fin (k+1)) (f : Fin (l+1) ↪o Fin (m+1)) :
    HEq ((S.push ((c.sub e).arrow f)).comp (S.push (c.arrow e))).linear
      (S.push (c.arrow (f.trans e))).linear := by
  have eq : ((S.push ((c.sub e).arrow f)).comp (S.push (c.arrow e))).linear =
      (S.push ((c.arrow e).trans ((c.sub e).arrow f))).linear := by
    apply AddMonoidHom.ext
    intro x
    rw [Model.Map.comp_linear,S.push_comp]
  rw [eq]
  exact push_heq (S := S) (congrArg Cell.first (c.val.sub_trans e f)) (c.val.arrow_trans e f)

abbrev carrier : Carrier (SmallCell p B ρ) p where
  D w := S.D w.first
  L := D.L
  A w := D.atoms w.first
  P w := D.P w.first
  Q := D.Q
  contract := D.T
  face := SmallCell.face
  F c i := S.push (c.faceArrow i)
  G c i := D.G c i.succAboveOrderEmb
  image c i := D.image (c.faceArrow i)
  F_keep := by
    intro k c i u m x hx
    exact D.push_keep (c.faceArrow i) u hx
  G_keep := by
    intro k c i u m x _
    exact D.Gkeep c i.succAboveOrderEmb u x
  F_mixed := by
    intro k c i m x hx hm
    exact D.push_mixed (c.faceArrow i) hx hm
  diamond := sub_diamond (W := SmallCell p B ρ)
    (fun c => S.D c.first) D.L SmallCell.sub (fun c e => S.push (c.arrow e))
    D.G (fun c e f => Subtype.ext (c.val.sub_trans e f)) (Fcomp S) D.Gcomp

end Atlas
end HTRange.R
