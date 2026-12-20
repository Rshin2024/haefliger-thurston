import FourierAgeBounds
/-!
# One combined statement for the actual changed rows
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Age
open Finsupp hiding some
open Wall Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Bridge.Scale
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall.Tuples.Tensor Wall.Tuples.Relative
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets

variable {ι I J : Type} [Fintype ι] {D C k n m p r v ν : ℕ}
  {s i : I} {j : J} {h : I → ℕ} {l : J → ℕ}
  {w : Col (I × J) (Actual ι)} {a b : Actual ι}
  {R : Scale (Actual ι)} {S : Tags I} {V : Tags J}
  {X : Matrix (shape (Actual ι)) h} {Y : Matrix (shape (Actual ι)) l}
  {Z : ℕ → Set (Lifts ι)} {U : Set (Lifts ι)}


open Center
variable [DecidableEq ι] {z : Mix.Profile} {P : Wall.Price} {θ : ℝ}
  {t : Bootstrap.Parameters} {T : Bootstrap.Tower t} {ok : T.Ready m} {e : t.ε≤θ}
  {v : Mix.Permit (schedule n ok e ∅) U z P D p}

abbrev active (n : ℕ) (ok : T.Ready m) (e : t.ε≤θ) :=
  schedule n ok e (∅ : Set (Space ι))

theorem changed_rows (u : Mix.Output ok e (Mix.carry t) v)
    (oldRows : v.guard.scale.Rows S h (fun _ => false) X.row p 0)
    {g : Grades h ν} (oldPay : Old X S Z g C p D)
    (cost : 2^D≤C) {q : I × (formalResolution ι (Tower.radius T m) n).index}
    (a : (Scale.joint S (Mix.assigned (active (ι:=ι) n ok e) z D p)).ok k q)
    (small : ht h (formalResolution ι (Tower.radius T m) n).height q < p)
    (d : k+(Scale.expense p+3) ≤ D) :
    let L := (formalResolution ι (Tower.radius T m) n).height
    let A := Mix.contraction (active (ι:=ι) n ok e)
    let Z' := updated Z ν (motions v.guard.scale D)
    let α := (change X A).compare (node (Actual ι) q)
    let β := (change X A).matrix.row q
    α ∈ PaidAt Z' (ν+1) C ((g.raise L).val q) g.val ∧
      β ∈ PaidAt Z' (ν+1) C ((g.raise L).val q) (g.raise L).val ∧
      Bounds T m false α ∧ Bounds T m true β := by
  have a₀ := u.local_control
  have b := budget a₀ (Mix.room_price v) oldRows oldPay (source v.guard) cost small a (by omega)
  have c := a₀.change_rows (Mix.room_price v) oldRows small a
  exact ⟨b.1,b.2,batch u c.1 d,batch u c.2 d⟩

end HaefligerThurston.Fourier.Tower.Age
