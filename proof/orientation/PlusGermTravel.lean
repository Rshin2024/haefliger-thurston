import PlusGermMotion

/-!
# Unanchored motion using the signs of any coherent family
-/
noncomputable section
namespace HaefligerThurston.Geometric.Plus.Indexed
open scoped Topology unitInterval
open Filter ReadCut
open Hur (S)
variable {n k : ℕ} {L : System n} (R : Indexed L)
    {z : L.D.Space} {M : ℝ → G n} {r : ℝ} {i : IX k} {t : S k}

def travel (z : L.D.Space) (M : ℝ → G n) (s : I) : L.D.Space :=
  let q := (exists_live L.D z).choose
  R.move q (M q) z s

lemma travel_at (hM : L.Coherent z M) (s : I) (hr : Live L.D r z) :
    R.travel z M s = R.move r (M r) z s :=
  R.move_change hM s (exists_live L.D z).choose_spec hr

lemma travel_cell (a : L.D.obj k) (hM : L.Coherent (L.D.cell t a) M)
    (s : I) (h : At t r i) :
    R.travel (L.D.cell t a) M s = R.blend t a (L.adjust a i (M r)) s :=
  (R.travel_at hM s (at_live h _ _)).trans (R.move_at _ _ _ h)

lemma travel_zero (hM : L.Coherent z M) : R.travel z M 0 = z := by
  induction z using Quot.ind with
  | mk p =>
    obtain ⟨j,u,a⟩ := p
    obtain ⟨q,l,hl⟩ := exists_live L.D (L.D.cell u a)
    exact (R.travel_cell a hM 0 hl).trans (R.start _ _ _)

lemma travel_one (b : L.oriented.Space) (hM : L.Coherent z M) :
    R.travel z M 1 = L.forget.realize (L.correct b z M) := by
  induction z using Quot.ind with
  | mk p =>
    obtain ⟨j,u,a⟩ := p
    obtain ⟨q,l,hl⟩ := exists_live L.D (L.D.cell u a)
    exact (R.travel_cell a hM 1 hl).trans
      ((R.finish _ _ _).trans (congrArg L.forget.realize (L.correct_cell b a hM hl).symm))

lemma travel_fixed (a : L.oriented.Space) (hM : L.Coherent (L.forget.realize a) M)
    (h : ∀ r, Live L.D r (L.forget.realize a) → Positive (M r)) (s : I) :
    R.travel (L.forget.realize a) M s = L.forget.realize a := by
  induction a using Quot.ind with
  | mk p =>
    obtain ⟨j,u,A⟩ := p
    obtain ⟨q,l,hl⟩ := exists_live L.D (L.D.cell u A.val)
    have eq : L.adjust A.val l (M q) = (fun _ => 1) :=
      funext fun j => change_pos ((A.property l j).mul (h q ⟨l,hl⟩))
    exact (R.travel_cell A.val hM s hl).trans
      ((congrArg (fun U => R.blend u A.val U s) eq).trans (R.fixed _ _ _))

lemma travel_cont {X : Type} [TopologicalSpace X] {z : X → L.D.Space}
    {M : X → ℝ → G n} (hz : Continuous z) (hM : ∀ x, L.Coherent (z x) (M x))
    (hc : ∀ x r, Live L.D r (z x) → ∀ᶠ y in 𝓝 x, Positive (M y r) ↔ Positive (M x r))
    {s : X → I} (hs : Continuous s) : Continuous (fun x => R.travel (z x) (M x) (s x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨r,h⟩ := exists_live L.D (z x)
  have c := (R.move_cont (M x r) (s x) h).comp (f:=fun y => (z y,s y))
    (x:=x) (hz.prodMk hs).continuousAt
  apply c.congr_of_eventuallyEq
  filter_upwards [((isOpen_live L.D r).preimage hz).mem_nhds (x:=x) h,hc x r h] with y hy he
  exact (R.travel_at (hM y) _ hy).trans (R.move_sign he _ hy)

end HaefligerThurston.Geometric.Plus.Indexed
