import Range.MTypes

/-! Distinguished compactly supported plots and the one-vertex condition. -/
noncomputable section
namespace HTRange
open FiniteTransport Critical.Component Critical.Shift
variable {n r k : ℕ} {M : Marks} {U : Set (E n)}

def xBase (n r : ℕ) (U : Set (E n)) (k : ℕ) : XObj n r U k :=
  ⟨⟨fun _ => 1,Family.one r,rfl⟩,
    ∅,isCompact_empty,Set.empty_subset _,fun _ => Supported.one _⟩

def yBase (n r : ℕ) (M : Marks) (U : Set (E n)) (k : ℕ) : YObj n r M U k where
  base := xBase n r U k
  entry _ _ := xBase n r U k
  disjoint := by
    intro i j _
    apply Set.disjoint_left.mpr
    rintro _ ⟨_,_,h⟩
    exact (h rfl).elim

def zBase (n r : ℕ) (M : Marks) (U : Set (E n)) (k : ℕ) : ZObj n r M U k :=
  (yBase n r M U k).cls

@[ext] theorem XObj.ext {x y : XObj n r U k}
    (h : ∀ t, x.val.val t = y.val.val t) : x = y :=
  Subtype.ext (Plot.ext h)

theorem XObj.vertex (x : XObj n r U 0) : x = xBase n r U 0 := by
  have he (p : Δ 0) (j : Fin 1) : p.val j = 1 := by
    rw [Subsingleton.elim j 0]
    simpa using p.property.2
  apply XObj.ext
  intro t
  have ht : t = origin 0 := Subtype.ext (funext fun j => (he t j).trans (he _ j).symm)
  rw [ht]
  exact x.val.start

theorem YObj.vertex (x : YObj n r M U 0) : x = yBase n r M U 0 :=
  YObj.ext x.base.vertex fun i l => (x.entry i l).vertex

theorem ZObj.vertex (x : ZObj n r M U 0) : x = zBase n r M U 0 := by
  induction x using Quotient.inductionOn with
  | _ y => exact congrArg YObj.cls y.vertex

end HTRange
