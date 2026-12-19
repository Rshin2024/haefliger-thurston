import FourierScopeTorus
/-!
# Switched-clock control retains exactly the chosen translation symmetries
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Scope
open Finsupp hiding some
open Wall Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Bridge.Scale
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall.Tuples.Tensor Wall.Tuples.Relative

variable {G I J : Type} [Group G] {D k l₀ n m p r v : ℕ}
  {s t i : I} {j : J} {h : I → ℕ} {l : J → ℕ}
  {x : Col I G} {y : Col J G} {w : Col (I × J) G} {a b : G}
  {S : Tags I} {V : Tags J} {τ : I → Bool} {η : J → Bool}
  {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
  {B : Subgroup G} {P : Wall.Price} {F : I → Prop}

open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open Center
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius}
  {s : Schedule ι H n} {L : Set (Space ι)}

def charge (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (n p : ℕ) :=
  Wall.Tuples.allowance ⌈H.val⌉₊ (p+Mix.row ι n p+Mix.hom ι n p)

lemma local_off (s : Schedule ι H n) (e : ¬s.Live 0)
    (d : charge ι H n p ≤ P.w 0) :
    Scale.Local (Mix.contraction s) (scale (group s.sym) P) (family H n s.sym) p where
  root _ := (((formalResolution ι H n).active s (p+1) 0 _).mp
    ((formalResolution ι H n).base_ok s (p+1) 0)).2
  rows k j h a := by
    have q : (Mix.Y s p).ok p j := (labels_all s e p _ _).mpr ⟨h.trans (Nat.le_succ _),a⟩
    have v := send s P (k+1) (Mix.row_terms s Set.univ q)
    exact v.enlarge (((pricing ⌈H.val⌉₊).mono (Nat.le_add_right _ _)).trans
      (d.trans (P.mono (Nat.zero_le k))))
  contract k m h x a := by
    have v := send s P (k+1) (Mix.hom_terms s Set.univ h (accept s P k e a h))
    exact v.enlarge (((pricing ⌈H.val⌉₊).mono (Nat.add_le_add_right (Nat.le_add_right _ _) _)).trans
      (d.trans (P.mono (Nat.zero_le k))))

theorem local_control (s : Schedule ι H n) (L : Set (Space ι))
    (d : charge ι H n p ≤ P.w 0) :
    Scale.Local (Mix.contraction s) (scale (group L) P) (family H n L) p := by
  obtain ⟨r,ht,hu,ho⟩ := switch s L
  have a := local_off r ho d
  rw [Mix.contraction,ht,hu] at a
  exact a

lemma price (m : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (n p : ℕ) :
    ∃ P : Wall.Price, charge ι H n p ≤ P.w 0 ∧ m ≤ P.w 0 ∧ 2^p ≤ P.w 0 := by
  let A := charge ι H n p + m + 2^p
  have h : A ≤ (Mix.price 0 0 A).w 0 := by rw [Mix.price_formula];simp
  exact ⟨Mix.price 0 0 A,((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans h,
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans h,(Nat.le_add_left _ _).trans h⟩

end HaefligerThurston.Fourier.Tower.Scope
