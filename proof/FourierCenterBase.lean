import FourierClusters
import WallBalancedRate
/-!
# The geometric kernel and its frequency block

An arbitrary Wall block on the real frequency pairs has an actual
multiplicative identification with the central subgroup. This includes
the entire initial group at precision two.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Center
open Smooth Prefix Prefix.Graded Prefix.Torus Wall.Tuples
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n m : ℕ}

abbrev Low (ι : Type) [Fintype ι] (H : Radius) (n : ℕ) := F ι H n
abbrev High (ι : Type) [Fintype ι] (H : Radius) (n : ℕ) := F ι H (n+1)
abbrev Key (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (m : ℕ) :=
  Frequencies.Index ι (Stage.topRadius H m)
abbrev Piece (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (m : ℕ)
    (i : Key ι H m) := Multiplicative ↥(Frequencies.Piece i)
abbrev Layer (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (m : ℕ) :=
  Block (Piece ι H m)

abbrev Axis (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (n : ℕ) := Key ι H (n+1)
abbrev Factor (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (n : ℕ) := Piece ι H (n+1)
abbrev UpperBlock (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (n : ℕ) :=
  Layer ι H (n+1)

lemma nonempty (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (m : ℕ) :
    Nonempty (Key ι H m) := by
  let L := Stage.topRadius H m
  have h := zero_le_one.trans (Stage.topRadius_one H m)
  exact ⟨Frequencies.locator L 0 ((box_iff h).mpr (by rw [norm_zero];exact h))⟩

theorem balanced (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (m : ℕ) :
    ∃ b : Layer ι H m, b.Valid (Nat.clog 2 (Fintype.card (Key ι H m))) := by
  have := nonempty ι H m
  exact Block.balanced _

lemma key_count (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (m : ℕ) :
    (Fintype.card (Key ι H m):ℝ) ≤ Graded.count ι (Stage.topRadius H m) :=
  Frequencies.card _ (zero_le_one.trans (Stage.topRadius_one _ _))

def asProduct (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (m : ℕ) :
    Multiplicative (Frequencies.Family ι (Stage.topRadius H m)) ≃* (∀ i, Piece ι H m i) where
  toFun f i := Multiplicative.ofAdd (f.toAdd i)
  invFun f := Multiplicative.ofAdd (fun i => (f i).toAdd)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

def kernel (b : Layer ι H m) : b.space ≃* ↥(Stage.Last ι H m) :=
  b.equiv.trans ((Stage.Last.split ι H m).trans (asProduct ι H m)).symm

def inject (b : Layer ι H m) : b.space →* F ι H m :=
  (Stage.Last ι H m).subtype.comp (kernel b).toMonoidHom

lemma inject_apply (b : Layer ι H m) (z : b.space) :
    inject b z = (kernel b z).val := rfl

lemma inject_central (b : Layer ι H m) (z : b.space) (x : F ι H m) :
    inject b z * x = x * inject b z := Stage.Last.central (kernel b z) x

lemma inject_last (b : Layer ι H m) (z : b.space) :
    Top m (inject b z).jet := (kernel b z).property

lemma inject_injective (b : Layer ι H m) : Function.Injective (inject b) :=
  fun _ _ h => (kernel b).injective (Subtype.ext h)

lemma space_comm (b : Layer ι H m) (x y : b.space) : x*y=y*x := by
  apply inject_injective b
  rw [map_mul,map_mul,inject_central]

lemma coordinate_eq (b : Layer ι H m) (z : b.space) (i : Key ι H m) :
    (b.coord i z).toAdd = ((Stage.Last.split ι H m) (kernel b z)).toAdd i := by
  have e : ((Stage.Last.split ι H m).trans (asProduct ι H m)) (kernel b z) = b.equiv z :=
    MulEquiv.apply_symm_apply _ _
  exact congrArg Multiplicative.toAdd (congrFun e i).symm

theorem initial_bijective (b : Layer ι H 0) : Function.Bijective (inject b) := by
  refine ⟨inject_injective b,fun x => ?_⟩
  have hx : x ∈ Stage.Last ι H 0 := by rw [Stage.last_initial];trivial
  exact ⟨(kernel b).symm ⟨x,hx⟩,by rw [inject_apply,MulEquiv.apply_symm_apply]⟩

def initial (b : Layer ι H 0) : b.space ≃* F ι H 0 :=
  MulEquiv.ofBijective (inject b) (initial_bijective b)

end HaefligerThurston.Fourier.Center
