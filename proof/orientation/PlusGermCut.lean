import PlusGermData
import ReadCutGroup

/-!
# Changing signs at a live cut

Orient the whole string from the frame at one vertex. The resulting
point of the positive realization is independent of deleting a
zero-weight vertex, and depends only on the sign at the cut.
-/
noncomputable section
namespace HaefligerThurston.Geometric.Plus.System
open scoped Topology Classical
open Filter ReadCut Hur
variable {n k : ℕ} {r s : ℝ} {t : S k} {i : IX k}
variable (L : System n) (b : L.oriented.Space)

def localRead (r : ℝ) (M : G n) (t : S k) (a : L.D.obj k) : L.oriented.Space :=
  if ∃ i, At t r i then L.oriented.cell t (L.orient a (pick t r) M) else b

lemma localRead_at (M : G n) (a : L.D.obj k) (h : At t r i) :
    L.localRead b r M t a = L.oriented.cell t (L.orient a i M) := by
  rw [localRead,ite_eq_left (show ∃ j, At t r j from ⟨i,h⟩),pick_eq h]

lemma localRead_face (p : IX (k+1)) (M : G n) (a : L.D.obj (k+1)) :
    L.localRead b r M (Hur.insert p t) a = L.localRead b r M t (L.D.face k p a) := by
  by_cases h : ∃ j, At t r j
  · obtain ⟨j,hj⟩ := h
    rw [L.localRead_at _ _ _ ((at_insert p).mpr hj),L.localRead_at _ _ _ hj,
      Diagram.cell_glue,L.orient_face]
  simp only [localRead,exists_insert,ite_eq_right h]

def read (r : ℝ) (M : G n) (z : L.D.Space) : L.oriented.Space :=
  Quot.lift (fun p : L.D.Pieces => L.localRead b r M p.2.1 p.2.2)
    (by rintro _ _ h; cases h; exact L.localRead_face _ _ _ _) z

lemma read_at (M : G n) (a : L.D.obj k) (h : At t r i) :
    L.read b r M (L.D.cell t a) = L.oriented.cell t (L.orient a i M) :=
  L.localRead_at _ _ _ h

lemma read_cont (M : G n) {z : L.D.Space} (h : Live L.D r z) :
    ContinuousAt (L.read b r M) z := by
  apply continuousAt_cells (isOpen_live L.D r) _ h
  rintro j p ⟨l,hl⟩
  have c : Continuous (fun q : S j × L.D.obj j =>
      L.oriented.cell q.1 (L.orient q.2 l M)) :=
    (L.oriented.cell_continuous j).comp (continuous_fst.prodMk
      ((L.orient_cont j l).comp (continuous_snd.prodMk continuous_const)))
  apply c.continuousAt.congr_of_eventuallyEq
  filter_upwards [((at_open r l).preimage continuous_fst).mem_nhds (x:=p) hl] with q hq
  exact L.read_at _ _ _ hq

lemma read_sign (M : G n) {z : L.D.Space} (h : Live L.D r z) :
    L.read b r (change M) z = L.read b r M z := by
  induction z using Quot.ind with
  | mk p =>
    obtain ⟨j,u,a⟩ := p
    obtain ⟨l,hl⟩ := h
    exact (L.read_at b _ a hl).trans ((congrArg (L.oriented.cell u)
      (L.orient_sign a l M)).trans (L.read_at b _ a hl).symm)

def Coherent (z : L.D.Space) (M : ℝ → G n) : Prop :=
  ∀ r s, Live L.D r z → Live L.D s z →
    edge (G n) r s (L.linear.realize z) * M r = M s

lemma read_change {M : ℝ → G n} {z : L.D.Space} (hM : L.Coherent z M)
    (hr : Live L.D r z) (hs : Live L.D s z) :
    L.read b r (M r) z = L.read b s (M s) z := by
  rw [← hM r s hr hs]
  clear hM
  induction z using Quot.ind with
  | mk p =>
    obtain ⟨j,u,a⟩ := p
    obtain ⟨l,hl⟩ := hr
    obtain ⟨m,hm⟩ := hs
    change L.read b r _ (L.D.cell u a) =
      L.read b s (edge _ r s ((bar (G n)).cell u (L.linear.app j a)) * M r) (L.D.cell u a)
    rw [L.read_at b _ a hl,L.read_at b _ a hm,edge_cell (L.linear.app j a) hl hm,L.orient_change]

def correct (z : L.D.Space) (M : ℝ → G n) : L.oriented.Space :=
  let r := (exists_live L.D z).choose
  L.read b r (M r) z

lemma correct_at {z : L.D.Space} {M : ℝ → G n}
    (hM : L.Coherent z M) (h : Live L.D r z) :
    L.correct b z M = L.read b r (M r) z :=
  L.read_change b hM (exists_live L.D z).choose_spec h

lemma correct_cell {M : ℝ → G n} (a : L.D.obj k)
    (hM : L.Coherent (L.D.cell t a) M) (h : At t r i) :
    L.correct b (L.D.cell t a) M = L.oriented.cell t (L.orient a i (M r)) :=
  (L.correct_at b hM (at_live h L.D a)).trans (L.read_at _ _ _ h)

lemma correct_fixed (v : L.oriented.Space) {M : ℝ → G n}
    (hM : L.Coherent (L.forget.realize v) M)
    (hp : ∀ r, Live L.D r (L.forget.realize v) → Positive (M r)) :
    L.correct b (L.forget.realize v) M = v := by
  induction v using Quot.ind with
  | mk p =>
    obtain ⟨j,u,a⟩ := p
    obtain ⟨r,hr⟩ := exists_live L.D (L.D.cell u a.val)
    obtain ⟨l,hl⟩ := hr
    exact (L.correct_cell b a.val hM hl).trans (congrArg (L.oriented.cell u)
      (L.orient_fixed a l (hp r ⟨l,hl⟩)))

lemma correct_cont {X : Type} [TopologicalSpace X] {z : X → L.D.Space}
    {M : X → ℝ → G n} (hz : Continuous z) (hM : ∀ x, L.Coherent (z x) (M x))
    (hc : ∀ x r, Live L.D r (z x) → ∀ᶠ y in 𝓝 x, Positive (M y r) ↔ Positive (M x r)) :
    Continuous (fun x => L.correct b (z x) (M x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨r,h⟩ := exists_live L.D (z x)
  apply ((L.read_cont b (change (M x r)) h).comp hz.continuousAt).congr_of_eventuallyEq
  filter_upwards [((isOpen_live L.D r).preimage hz).mem_nhds (x:=x) h,hc x r h] with y hy he
  exact (L.correct_at b (hM y) hy).trans ((L.read_sign b _ hy).symm.trans
    (congrArg (fun a => L.read b r a (z y)) (change_eq he)))

end HaefligerThurston.Geometric.Plus.System
