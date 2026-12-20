import FiniteDirect.SumGrid

/-!
# Packed arrays

Only admissible grids must pack multiplicatively. The function P on all
grids can be extended arbitrarily off the subgroup D. The hypothesis
`factors` concerns the base alone, so its factors may use an enlarged
support radius. In particular it does not assert that any lifts commute.
-/

open scoped Classical commutatorElement
namespace FiniteOrderTools.Summation
noncomputable section
variable {G E F : Type} [Group G] [Group E] [Group F]

structure Packing (C : Central E G) (F : Type) [Group F] where
  D : Subgroup (Grid F)
  P : Grid F → G
  mul : ∀ {x y}, x ∈ D → y ∈ D → P (x*y) = P x * P y
  cut : ∀ {x}, x ∈ D → ∀ m, mask m x ∈ D
  get : ∀ {x}, x ∈ D → ∀ s k, pick s k x ∈ D
  col : ∀ {x}, x ∈ D → colUp x ∈ D
  up : ∀ {x}, x ∈ D → rowUp x ∈ D
  down : ∀ {x}, x ∈ D → rowDown x ∈ D
  factors : ∀ {x y}, x ∈ D → y ∈ D → Apart x y → Central.FactorsAgainst (P x) (P y)
  T : MulAut E
  R : MulAut E
  Tfix : C.Fixes T
  Rfix : C.Fixes R
  square : ∀ e, C.p (R (T e)) = C.p (T (R e))
  col_spec : ∀ {x}, x ∈ D → ∀ {e}, C.p e = P x → C.p (T e) = P (colUp x)
  up_spec : ∀ {x}, x ∈ D → ∀ {e}, C.p e = P x → C.p (R e) = P (rowUp x)

namespace Packing

variable {C : Central E G} (B : Packing C F)

@[simp] lemma one : B.P 1 = 1 := by
  have h := B.mul B.D.one_mem B.D.one_mem
  rw [one_mul] at h
  exact mul_left_cancel ((mul_one _).trans h).symm

lemma inv {x : Grid F} (hx : x ∈ B.D) : B.P x⁻¹ = (B.P x)⁻¹ := by
  apply mul_left_cancel (a := B.P x)
  rw [← B.mul hx (B.D.inv_mem hx), mul_inv_cancel, mul_inv_cancel, B.one]

/-- The restriction to admissible arrays is a homomorphism. -/
def hom : B.D →* G where
  toFun x := B.P x.val
  map_one' := B.one
  map_mul' x y := B.mul x.property y.property

lemma comm_mem {x y : Grid F} (hx : x ∈ B.D) (hy : y ∈ B.D) :
    ⁅x,y⁆ ∈ B.D := by
  rw [commutatorElement_def]
  exact B.D.mul_mem (B.D.mul_mem (B.D.mul_mem hx hy) (B.D.inv_mem hx)) (B.D.inv_mem hy)

lemma P_comm {x y : Grid F} (hx : x ∈ B.D) (hy : y ∈ B.D) :
    B.P ⁅x,y⁆ = ⁅B.P x, B.P y⁆ :=
  map_commutatorElement B.hom (⟨x,hx⟩ : B.D) (⟨y,hy⟩ : B.D)

lemma col_iter_mem {x : Grid F} (hx : x ∈ B.D) (k : ℕ) :
    (colUp^[k]) x ∈ B.D := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact B.col ih

lemma col_iter {x : Grid F} (hx : x ∈ B.D) {e : E} (he : C.p e = B.P x) (k : ℕ) :
    C.p ((B.T^k) e) = B.P ((colUp^[k]) x) := by
  induction k with
  | zero => exact he
  | succ k ih =>
    rw [pow_succ',Function.iterate_succ_apply']
    exact B.col_spec (B.col_iter_mem hx k) ih

lemma col_back {x : Grid F} (hx : x ∈ B.D) {s : Start} {k : ℕ}
    {e : E} (he : C.p e = B.P (pick s k x)) :
    C.p ((B.T^k) e) = B.P (mask (Slot s k) x) := by
  rw [B.col_iter (B.get hx s k) he, col_pick_self]

theorem separated {x y : Grid F} (hx : x ∈ B.D) (hy : y ∈ B.D)
    (h : Apart x y) {e f : E} (he : C.p e = B.P x) (hf : C.p f = B.P y) :
    Commute e f := by
  apply C.commute_of_factors
  rw [he,hf]
  exact B.factors hx hy h

lemma disjoint_lifts {x y : Grid F} (hx : x ∈ B.D) (hy : y ∈ B.D)
    {m n : Cut} (h : ∀ i j, m i j → ¬n i j) :
    Commute (C.lift (B.P (mask m x))) (C.lift (B.P (mask n y))) :=
  B.separated (B.cut hx m) (B.cut hy n) (mask_apart h x y) (C.p_lift _) (C.p_lift _)

structure Good (w : Table F) : Prop where
  a : w.a ∈ B.D
  b : w.b ∈ B.D
  u : w.u ∈ B.D

variable {B} {w v : Table F}
namespace Good

lemma c (hw : B.Good w) : w.c ∈ B.D := B.comm_mem hw.a hw.b

lemma select (hw : B.Good w) (p : Row → Prop) : B.Good (w.select p) :=
  ⟨B.cut hw.a _,B.cut hw.b _,by rw [Table.u_select];exact B.cut hw.u _⟩

lemma rise (hw : B.Good w) : B.Good w.rise :=
  ⟨B.up hw.a,B.up hw.b,by rw [Table.u_rise];exact B.up hw.u⟩

lemma next (hw : B.Good w) : B.Good w.next :=
  ⟨B.down hw.a,B.down hw.b,B.down hw.u⟩

end Good
variable (B)

lemma good_blank : B.Good Table.blank :=
  ⟨B.D.one_mem,B.D.one_mem,by rw [Table.u_blank];exact B.D.one_mem⟩

/-- The lifted commutator on a masked portion of the grid. -/
def piece (w : Table F) (m : Cut) : E :=
  C.bracket (B.P (mask m w.a)) (B.P (mask m w.b))

def whole (w : Table F) : E := C.bracket (B.P w.a) (B.P w.b)

def Z (w : Table F) : E := C.charge B.T (B.P w.u) (B.whole w)

lemma p_piece (hw : B.Good w) (m : Cut) :
    C.p (B.piece w m) = B.P (mask m w.c) := by
  rw [piece, C.p_bracket, Table.c, mask_comm, B.P_comm (B.cut hw.a m) (B.cut hw.b m)]

lemma p_whole (hw : B.Good w) : C.p (B.whole w) = B.P w.c := by
  rw [whole, C.p_bracket,Table.c,B.P_comm hw.a hw.b]

lemma piece_mul (hw : B.Good w) {m n : Cut}
    (h : ∀ i j, m i j → ¬n i j) :
    C.bracket (B.P (mask m w.a) * B.P (mask n w.a))
      (B.P (mask m w.b) * B.P (mask n w.b)) = B.piece w m * B.piece w n :=
  C.bracket_mul (B.disjoint_lifts hw.a hw.a h) (B.disjoint_lifts hw.a hw.b h)
    (B.disjoint_lifts hw.b hw.a h) (B.disjoint_lifts hw.b hw.b h)

lemma whole_split (hw : B.Good w) (m : Cut) :
    B.whole w = B.piece w m * B.piece w (away m) := by
  have split {x : Grid F} (hx : x ∈ B.D) :
      B.P x = B.P (mask m x) * B.P (mask (away m) x) := by
    rw [← B.mul (B.cut hx m) (B.cut hx (away m)),mask_split]
  rw [whole,split hw.a, split hw.b]
  exact B.piece_mul hw (fun _ _ h e => e h)

theorem Z_kernel (hw : B.Good w) : C.p (B.Z w) = 1 := by
  apply C.charge_kernel
  rw [B.col_spec hw.u (C.p_lift _),B.p_whole hw, ← B.mul (B.col hw.u) hw.c, w.recurrence]

@[simp] lemma Z_blank : B.Z Table.blank = 1 := by
  rw [Z, Table.u_blank,whole]
  change C.charge B.T (B.P 1) (C.bracket (B.P 1) (B.P 1)) = 1
  rw [B.one, C.bracket_one, C.charge_one B.Tfix]

lemma whole_rise (hw : B.Good w) : B.R (B.whole w) = B.whole w.rise := by
  rw [whole,Central.bracket,map_commutatorElement]
  exact (C.bracket_eq (B.up_spec hw.a (C.p_lift _)) (B.up_spec hw.b (C.p_lift _))).symm

theorem Z_rise (h : Perfect G) (hw : B.Good w) : B.Z w.rise = B.Z w := by
  apply C.charge_shift B.Tfix B.Rfix (C.commuting_lifts h B.R B.T B.Rfix B.Tfix B.square)
    (B.Z_kernel hw) _ (B.whole_rise hw)
  rw [Table.u_rise]
  exact B.up_spec hw.u (C.p_lift _)

theorem Z_partition (hw : B.Good w) {p q : Row → Prop} (h : ∀ i, p i → ¬q i) :
    B.Z (w.select (fun i => p i ∨ q i)) = B.Z (w.select p) * B.Z (w.select q) := by
  have join {x : Grid F} (hx : x ∈ B.D) :
      B.P (mask (rows (fun i => p i ∨ q i)) x) =
        B.P (mask (rows p) x) * B.P (mask (rows q) x) := by
    rw [mask_combine h, B.mul (B.cut hx _) (B.cut hx _)]
  have hwhole : B.whole (w.select (fun i => p i ∨ q i)) =
      B.whole (w.select p) * B.whole (w.select q) := by
    unfold whole Table.select
    simp only [join hw.a, join hw.b]
    exact B.piece_mul hw (m := rows p) (n := rows q) (fun i _ => h i)
  have hu : B.P (w.select (fun i => p i ∨ q i)).u =
      B.P (w.select p).u * B.P (w.select q).u := by
    simp only [Table.u_select,join hw.u]
  rw [Z, hwhole, hu]
  apply C.charge_mul B.Tfix (B.Z_kernel (hw.select p))
  rw [Table.u_select]
  exact B.separated (B.cut hw.c _) (B.col (B.cut hw.u _)) (col_apart h _ _)
    (B.p_piece hw _) (B.col_spec (B.cut hw.u _) (C.p_lift _))

/-- Removing the first row costs its charge. If the renumbered tail
has the same charge as the original grid, the first charge is trivial. -/
theorem Z_cancel (h : Perfect G) (hw : B.Good w) (ht : B.Z w = B.Z w.next) :
    B.Z (w.select (fun i => i.2 = 0)) = 1 := by
  have hpart := B.Z_partition hw (p := fun i => i.2 = 0)
    (q := fun i => i.2 ≠ 0) (fun _ e ne => ne e)
  have hall : w.select (fun i => i.2 = 0 ∨ i.2 ≠ 0) = w := by
    have hm (x : Grid F) : mask (rows (fun i => i.2 = 0 ∨ i.2 ≠ 0)) x = x := by
      funext i j
      exact ite_eq_left (show rows (fun i => i.2 = 0 ∨ i.2 ≠ 0) i j from em _)
    simp [Table.select,hm]
  rw [hall,← w.rise_next, B.Z_rise h hw.next, ht] at hpart
  exact mul_right_cancel (hpart.symm.trans (one_mul _).symm)

end Packing
end
end FiniteOrderTools.Summation
