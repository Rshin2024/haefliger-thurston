import Range.GBase
import Range.MTypes
import Range.LOpenData

/-!
# Pointwise descriptions of fixed and moving changes of coordinates

The moving formula holds on the whole source carrier. Outside its
initial image all transformed entries agree with their common base.
A fixed chart additionally fixes every such point.
-/
noncomputable section
namespace HTRange.Local
open FiniteTransport Critical.Component

variable {n r k : ℕ} {M : Marks} {U V : Set (E n)}

structure Sends (f : E n → E n) (x : XObj n r U k) (y : XObj n r V k) : Prop where
  onSet : ∀ t a, a ∈ U → y.val.val t (f a) = f (x.val.val t a)
  off : ∀ t a, a ∉ f '' U → y.val.val t a = a

def CanPush (r : ℕ) (U V : Set (E n)) (f : E n → E n) : Prop :=
  ∀ {k : ℕ} (x : XObj n r U k), ∃ y : XObj n r V k, Sends f x y

structure Acts (F : Δ k → E n → E n) (x : YObj n r M U k) (y : YObj n r M V k) : Prop where
  base : ∀ t a, a ∈ U → y.base.val.val t (F (origin k) a) = F t (x.base.val.val t a)
  entry : ∀ i l t a, a ∈ U →
    (y.entry i l).val.val t (F (origin k) a) = F t ((x.entry i l).val.val t a)
  off : ∀ i l t b, b ∉ F (origin k) '' U →
    (y.entry i l).val.val t b = y.base.val.val t b

structure Pushes (f : E n → E n) (x : YObj n r M U k) (y : YObj n r M V k) : Prop where
  base : Sends f x.base y.base
  entry : ∀ i l, Sends f (x.entry i l) (y.entry i l)

theorem Pushes.acts {f : E n → E n} {x : YObj n r M U k} {y : YObj n r M V k}
    (h : Pushes f x y) : Acts (fun _ => f) x y :=
  ⟨h.base.onSet,fun i l => (h.entry i l).onSet,
    fun i l t b hb => ((h.entry i l).off t b hb).trans (h.base.off t b hb).symm⟩

end HTRange.Local
