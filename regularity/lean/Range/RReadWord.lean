import Range.RRead
import Range.RAgg

/-! Passing to the smallest supporting flag commutes both with deleting a
parameter and with restricting the original flag. The transfer along the
initial arrow therefore gives a well-defined evaluation of supported words. -/
noncomputable section
namespace HTRange.R
open FiniteOrderTools.AffinePlot
open scoped Classical

variable {p B h k m l : ℕ} {ρ : ℝ} {S : System p B}

namespace SmallCell

theorem sub_id (c : SmallCell p B ρ k) : c.sub (OrderEmbedding.id (Fin (k+1))) = c :=
  Subtype.ext c.val.sub_id

theorem arrow_id (c : SmallCell p B ρ k) :
    HEq (c.arrow (OrderEmbedding.id (Fin (k+1)))) (Arrow.id c.first) :=
  c.val.arrow_id

theorem sub_trans (c : SmallCell p B ρ k) (e : Fin (m+1) ↪o Fin (k+1))
    (f : Fin (l+1) ↪o Fin (m+1)) :
    (c.sub e).sub f = c.sub (f.trans e) :=
  Subtype.ext (c.val.sub_trans e f)

theorem arrow_trans (c : SmallCell p B ρ k) (e : Fin (m+1) ↪o Fin (k+1))
    (f : Fin (l+1) ↪o Fin (m+1)) :
    HEq ((c.arrow e).trans ((c.sub e).arrow f)) (c.arrow (f.trans e)) :=
  c.val.arrow_trans e f

theorem face_face (c : SmallCell p B ρ (k+2)) (i : Fin (k+3)) (j : Fin (k+2)) :
    (c.face i).face j = c.sub (j.succAboveOrderEmb.trans i.succAboveOrderEmb) :=
  c.sub_trans _ _

theorem faceArrow_trans (c : SmallCell p B ρ (k+2)) (i : Fin (k+3)) (j : Fin (k+2)) :
    HEq ((c.faceArrow i).trans ((c.face i).faceArrow j))
      (c.arrow (j.succAboveOrderEmb.trans i.succAboveOrderEmb)) :=
  c.arrow_trans _ _


private theorem same_embedding {i a : Fin (k+3)} {j b : Fin (k+2)}
    (h : i.succAbove ∘ j.succAbove = a.succAbove ∘ b.succAbove) :
    j.succAboveOrderEmb.trans i.succAboveOrderEmb =
      b.succAboveOrderEmb.trans a.succAboveOrderEmb :=
  DFunLike.ext _ _ (fun t => congrFun h t)

theorem diamond (c : SmallCell p B ρ (k+2)) (i a : Fin (k+3)) (j b : Fin (k+2))
    (h : i.succAbove ∘ j.succAbove = a.succAbove ∘ b.succAbove) :
    (c.face i).face j = (c.face a).face b := by
  rw [face_face, face_face, same_embedding h]

private theorem arrow_congr (c : SmallCell p B ρ k)
    {e f : Fin (m+1) ↪o Fin (k+1)} (he : e = f) : HEq (c.arrow e) (c.arrow f) := by
  subst f
  rfl

theorem arrow_diamond (c : SmallCell p B ρ (k+2)) (i a : Fin (k+3)) (j b : Fin (k+2))
    (h : i.succAbove ∘ j.succAbove = a.succAbove ∘ b.succAbove) :
    HEq ((c.faceArrow i).trans ((c.face i).faceArrow j))
      ((c.faceArrow a).trans ((c.face a).faceArrow b)) :=
  (c.faceArrow_trans i j).trans
    ((c.arrow_congr (same_embedding h)).trans (c.faceArrow_trans a b).symm)

end SmallCell


namespace NativeEval

variable (L : NativeEval S ρ)

/-- Only the supporting dimensions are read. The zero value outside the
admission tests will never be used in the calculation. -/
def read (α : Flag p B h) (v : Fin (k+1) → Point (p+1)) :
    (S.D α.first).A →+ S.Y.A :=
  if ok : h ≤ p ∧ k ≤ p ∧ Supported α v ∧ Narrow ρ v then
    (L.eval (smallNative α v ok.1 ok.2.1 ok.2.2.1 ok.2.2.2)).comp
      (S.push (nativeArrow α v ok.2.2.1)).linear
  else 0

theorem read_apply (α : Flag p B h) (v : Fin (k+1) → Point (p+1))
    (hh : h ≤ p) (hk : k ≤ p) (hv : Supported α v) (ht : Narrow ρ v)
    (x : (S.D α.first).A) :
    L.read α v x = L.eval (smallNative α v hh hk hv ht)
      ((S.push (nativeArrow α v hv)).linear x) := by
  rw [read, dite_eq_left (show h ≤ p ∧ k ≤ p ∧ Supported α v ∧ Narrow ρ v from
    ⟨hh, hk, hv, ht⟩)]
  rfl

private theorem transfer_congr {s : Shape p B} (c c' : SmallCell p B ρ k)
    (f : Arrow s c.first) (g : Arrow s c'.first) (hc : c.val = c'.val) (ha : HEq f g)
    (x : (S.D s).A) :
    L.eval c ((S.push f).linear x) = L.eval c' ((S.push g).linear x) := by
  have he : c = c' := Subtype.ext hc
  subst c'
  rw [eq_of_heq ha]

/-- Restricting to an original face and copying the input produces the
same evaluation, including for ordered selections that skip several faces. -/
theorem read_restrict (α : Flag p B h) (e : Fin (l+1) ↪o Fin (h+1))
    (v : Fin (k+1) → Point (p+1)) (hh : h ≤ p) (hk : k ≤ p)
    (hv : Supported (α.restrict e) v) (ht : Narrow ρ v) (x : (S.D α.first).A) :
    L.read α v x =
      L.read (α.restrict e) v ((S.push (α.initial e)).linear x) := by
  have hl : l ≤ p :=
    (show l ≤ h by simpa using Fintype.card_le_of_injective _ e.injective).trans hh
  rw [L.read_apply α v hh hk (hv.lift e) ht, L.read_apply _ _ hl hk hv ht,
    ← S.push_comp]
  exact L.transfer_congr _ _ _ _ (native_restrict α e v hv).symm
    (nativeArrow_restrict α e v hv).symm x

/-- Deleting parameters in the word selects the corresponding smaller
native cell and uses the composite of the two initial arrows. -/
theorem read_sub (α : Flag p B h) (v : Fin (k+1) → Point (p+1))
    (hh : h ≤ p) (hk : k ≤ p) (hv : Supported α v) (ht : Narrow ρ v)
    (e : Fin (l+1) ↪o Fin (k+1)) (x : (S.D α.first).A) :
    L.eval ((smallNative α v hh hk hv ht).sub e)
      ((S.push ((smallNative α v hh hk hv ht).arrow e)).linear
        ((S.push (nativeArrow α v hv)).linear x)) = L.read α (v ∘ e) x := by
  have hl : l ≤ p :=
    (show l ≤ k by simpa using Fintype.card_le_of_injective _ e.injective).trans hk
  have hn : Narrow ρ (v ∘ e) := fun i j => ht (e i) (e j)
  rw [L.read_apply _ _ hh hl (hv.sub e) hn, ← S.push_comp]
  exact L.transfer_congr _ _ _ _ (native_sub α v hv e) (nativeArrow_sub α v hv e) x


theorem read_grade (α : Flag p B h) (v : Fin (k+1) → Point (p+1))
    (hh : h ≤ p) (hk : k ≤ p) (hv : Supported α v) (ht : Narrow ρ v)
    {x : (S.D α.first).A} (hx : x ∈ (S.D α.first).grade m) :
    L.read α v x ∈ S.Y.grade (m+k) := by
  rw [L.read_apply α v hh hk hv ht x]
  exact L.grade (smallNative α v hh hk hv ht) ((S.push (nativeArrow α v hv)).grade hx)

theorem read_zero_d (α : Flag p B h) (v : Fin 1 → Point (p+1))
    (hh : h ≤ p) (hv : Supported α v) (ht : Narrow ρ v)
    {x : (S.D α.first).A} (hx : x ∈ (S.D α.first).grade m) :
    S.Y.d (L.read α v x) = L.read α v ((S.D α.first).d x) := by
  rw [L.read_apply α v hh (Nat.zero_le p) hv ht x,
      L.read_apply α v hh (Nat.zero_le p) hv ht _]
  exact (L.zero_d (smallNative α v hh (Nat.zero_le p) hv ht)
      ((S.push (nativeArrow α v hv)).grade hx)).trans
    (congrArg (L.eval (smallNative α v hh (Nat.zero_le p) hv ht))
      ((S.push (nativeArrow α v hv)).commute x))

theorem read_succ_d (α : Flag p B h) (v : Fin (k+2) → Point (p+1))
    (hh : h ≤ p) (hk : k+1 ≤ p) (hv : Supported α v) (ht : Narrow ρ v)
    {x : (S.D α.first).A} (hx : x ∈ (S.D α.first).grade m) :
    S.Y.d (L.read α v x) =
      (∑ i : Fin (k+2), (-1:ℤ)^i.val • L.read α (v ∘ i.succAbove) x) +
      (-1:ℤ)^(k+1) • L.read α v ((S.D α.first).d x) := by
  rw [L.read_apply α v hh hk hv ht x, L.read_apply α v hh hk hv ht _]
  refine (L.succ_d (smallNative α v hh hk hv ht)
    ((S.push (nativeArrow α v hv)).grade hx)).trans ?_
  rw [(S.push (nativeArrow α v hv)).commute]
  refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
  exact congrArg (fun z => (-1 : ℤ)^i.val • z)
    (L.read_sub α v hh hk hv ht i.succAboveOrderEmb x)

theorem read_mixed (α : Flag p B h) (v : Fin (k+1) → Point (p+1))
    (hh : h ≤ p) (hk : k ≤ p) (hv : Supported α v) (ht : Narrow ρ v)
    {x : (S.D α.first).A} (hmk : m+k ≤ p) (hx : x ∈ (S.D α.first).grade m)
    (hmix : x ∈ S.mixed α.first) : L.read α v x = 0 := by
  rw [L.read_apply α v hh hk hv ht x]
  exact L.mixed (smallNative α v hh hk hv ht) hmk ((S.push (nativeArrow α v hv)).grade hx)
    (L.mixed_push (nativeArrow α v hv) hx hmix)

/-- The structural laws of the native evaluation descend to supported
words by the initial arrow. -/
def wordEval : WordEval S ρ where
  eval := L.read
  grade := L.read_grade
  zero_d := L.read_zero_d
  succ_d := L.read_succ_d
  natural α j v hh hk hv ht x _ :=
    L.read_restrict α j.succAboveOrderEmb v hh hk hv ht x
  mixed := L.read_mixed

/-- The native cell used at a singleton flag. -/
def cornerCell (α : Flag p B 0) (hρ : 0 ≤ ρ) : SmallCell p B ρ 0 :=
  ⟨⟨0, α, fun _ => corner (α.dim 0), zero_mask α _ (WordEval.corner_supported α)⟩,
    Nat.zero_le _, Nat.zero_le _, Narrow.one _ hρ⟩

theorem wordEval_point (α : Flag p B 0) (hρ : 0 ≤ ρ) :
    L.wordEval.eval α (fun _ : Fin 1 => corner (α.dim 0)) = L.eval (cornerCell α hρ) := by
  let v := fun _ : Fin 1 => corner (α.dim 0)
  have hv : Supported α v := WordEval.corner_supported α
  have ht : Narrow ρ v := Narrow.one v hρ
  apply AddMonoidHom.ext
  intro x
  change L.read α v x = L.eval (cornerCell α hρ) x
  rw [L.read_apply α v (Nat.zero_le _) (Nat.zero_le _) hv ht]
  exact (L.transfer_congr _ (cornerCell α hρ) _ (Arrow.id α.first) (native_zero α v hv)
    (nativeArrow_zero α v hv) x).trans (congrArg (L.eval (cornerCell α hρ)) (S.push_id _ x))


/-- Sum all words of the common mesh. -/
def descent (hρ : 0 < ρ) : Descent S := L.wordEval.aggregate hρ

theorem descent_point (hρ : 0 < ρ) (α : Flag p B 0) :
    (L.descent hρ).U α = L.eval (cornerCell α hρ.le) :=
  (L.wordEval.aggregate_point hρ α).trans (L.wordEval_point α hρ.le)

end NativeEval
end HTRange.R
