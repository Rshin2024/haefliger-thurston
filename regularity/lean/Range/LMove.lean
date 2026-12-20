import Range.LChart
import Range.LMotion

/-!
# The exterior action of a moving chart

An ambient isotopy supplies a representative. The formulas on the
initial compact carrier and agreement of entries elsewhere determine
its quotient class independently of all extension choices.
-/
noncomputable section
namespace HTRange
open FiniteTransport Critical.Component Local

variable {n r j k : ℕ} {U U' V V' : Set (E n)} {M : Marks}
    (hr : 1 ≤ r) (hU : IsCompact U) (hV : IsOpen V)
    (F : ChartOn r (Δ k) U) (into : ∀ t, Set.MapsTo (F.f t) U V)

namespace Local

include hr hU hV in
theorem move_exists (into : ∀ t, Set.MapsTo (F.f t) U V) (x : YObj n r M U k) :
    ∃ y : YObj n r M V k, Acts F.f x y := by
  let s := origin k
  let P : ChartOn r Unit U :=
    ⟨fun _ => F.f s,F.jets.precomp (continuous_const (y := s)),
      fun _ => F.inj s,fun _ => F.reg s⟩
  obtain ⟨A,hA⟩ := F.motion hr hU hV into
  exact shifted (chart_push hr P (into s)) (F.inj s) rfl A hA x

def moveTuple (x : YObj n r M U k) : YObj n r M V k :=
  (move_exists hr hU hV F into x).choose

theorem tuple_spec (x : YObj n r M U k) :
    Acts F.f x (moveTuple hr hU hV F into x) :=
  (move_exists hr hU hV F into x).choose_spec

theorem inactive {x : YObj n r M U k} (h : ∀ a, a ∉ x.allActive) :
    x.cls = zBase n r M U k := by
  apply YObj.cls_eq.mpr
  refine ⟨?_,fun _ _ ha => False.elim (h _ ha)⟩
  intro i l t
  apply Equiv.ext
  intro a
  change x.w i l t a = a
  by_contra he
  exact h a ⟨i,(x.mem_active i a).mpr ⟨l,t,he⟩⟩

end Local

def move : ZObj n r M U k → ZObj n r M V k :=
  Quotient.map (moveTuple hr hU hV F into) (fun x y e =>
    YObj.cls_eq.mp ((tuple_spec hr hU hV F into x).respects
      (tuple_spec hr hU hV F into y) e))

theorem move_spec (x : YObj n r M U k) :
    ∃ y : YObj n r M V k, Acts F.f x y ∧ move hr hU hV F into x.cls = y.cls :=
  ⟨_,tuple_spec hr hU hV F into x,rfl⟩

theorem move_base (M : Marks) :
    move hr hU hV F into (zBase n r M U k) = zBase n r M V k := by
  let e := tuple_spec hr hU hV F into (yBase n r M U k)
  apply inactive (x := moveTuple hr hU hV F into (yBase n r M U k))
  intro a ha
  obtain ⟨b,⟨i,l,t,h⟩,_⟩ := e.allActive ha
  exact h rfl

theorem move_pull (G : ChartOn r (Δ j) U)
    (hg : ∀ t, Set.MapsTo (G.f t) U V) (v : Fin (j+1) → Fin (k+1))
    (he : ∀ t a, a ∈ U → F.f (stdSimplex.map v t) a = G.f t a)
    (x : ZObj n r M U k) :
    (move hr hU hV F into x).pull v = move hr hU hV G hg (x.pull v) := by
  induction x using Quotient.inductionOn with
  | _ x =>
    exact (((tuple_spec hr hU hV F into x).pull v).congr he).unique
      (tuple_spec hr hU hV G hg (x.pull v))

theorem move_const (G : ChartOn r Unit U) (hg : Set.MapsTo (G.f ()) U V)
    (he : ∀ t a, a ∈ U → F.f t a = G.f () a) (x : ZObj n r M U k) :
    move hr hU hV F into x = (zChart hr M G hg).f x := by
  induction x using Quotient.inductionOn with
  | _ x =>
    obtain ⟨y,hy,ey⟩ := zChart_spec hr G hg x
    exact (((tuple_spec hr hU hV F into x).congr (G:=fun _ => G.f ()) he).unique
      hy.acts).trans ey.symm

end HTRange
