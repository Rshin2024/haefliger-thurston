import PathsCollapseResult

/-! Checking filtration and its leading differential at individual
stations, after all incoming actions have been accounted for. -/

noncomputable section
namespace HaefligerThurston.Paths.Collapse
open Refinement
open scoped Classical

variable {I M G : Type} [AddCommGroup M] [AddCommGroup G]
  {k n p : ℕ} (H : I → ℕ)
  (V : ∀ h, Assembly.Complex (Slice H h → M))
  (step : (I → M) → I → M)

def Pointwise (d : M →+ M) : Prop :=
  ∀ k x i, (V k).d x i = d (x i)

lemma sign_apply {U : Type} (k : ℕ) (x : U → M) (u : U) :
    sign _ k x u = sign _ k (x u) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sign_succ,sign_succ,Pi.neg_apply,ih]

lemma filtered {d : M →+ M} (vertical : Pointwise H V d) {x : I → M}
    (h : Below H k x)
    (point : ∀ i, (∀ j, H i < H j → x j=0) → step x i = sign _ (H i) (d (x i))) :
    Below H k (step x) ∧ take H k (step x)=sign _ k ((V k).d (take H k x)) := by
  constructor
  · intro i hi
    rw [point i (fun j hj => h _ (hi.trans hj)),h _ hi,map_zero,map_zero]
  funext i
  rw [take_apply,point i.val (fun j hj => h _ (i.property ▸ hj)),sign_apply,vertical,take_apply,
    i.property]

theorem of_pointwise {d : M →+ M} (vertical : Pointwise H V d)
    (sub : ∀ x ∈ total H V (p+1), ∀ y ∈ total H V (p+1), step (x-y)=step x-step y)
    (down : ∀ x ∈ total H V (p+2), step x ∈ total H V (p+1))
    (square : ∀ x ∈ total H V (p+2), step (step x)=0)
    (point : ∀ n, n=p+1 ∨ n=p+2 → ∀ x ∈ total H V n,
      ∀ i, (∀ j, H i < H j → x j=0) → step x i = sign _ (H i) (d (x i))) :
    Layout H V p step where
  sub := sub
  down := down
  square := square
  filtered n hn _k _ x hx a := filtered H V step vertical a (point n hn x hx)

theorem of_additive (F : (I → M) →+ (I → M)) {d : M →+ M} (vertical : Pointwise H V d)
    (down : ∀ x ∈ total H V (p+2), F x ∈ total H V (p+1))
    (square : ∀ x ∈ total H V (p+2), F (F x)=0)
    (point : ∀ x : I → M, ∀ i, (∀ j, H i < H j → x j=0) → F x i = sign _ (H i) (d (x i))) :
    Layout H V p F :=
  of_pointwise H V F vertical (fun _ _ _ _ => map_sub F _ _) down square
    (fun _ _ _ _ => point _)

end HaefligerThurston.Paths.Collapse
