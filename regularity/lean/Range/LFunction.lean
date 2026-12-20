import Range.LCore
import Range.LPull
import Range.LMark
import Range.BIncl

/-!
# Fixed changes of chart on the exterior quotient

Conjugating every component and extending by the identity commutes with
rebasing. After the action, the source is visible only on active tracks.
-/
noncomputable section
namespace HTRange.Local
open FiniteOrderTools.Placement.Linear FiniteTransport Critical.Component

variable {n r j k : ℕ} {M : Marks} {U V W : Set (E n)}
    {x : YObj n r M U k} {y : YObj n r M V k} {z : YObj n r M W k}

theorem Acts.comp {f : E n → E n} {G : Δ k → E n → E n}
    (h : Acts G y z) (p : Pushes f x y) (into : Set.MapsTo f U V) :
    Acts (fun s => G s ∘ f) x z := by
  constructor
  · intro t a ha
    exact (h.base t (f a) (into ha)).trans (congrArg (G t) (p.base.onSet t a ha))
  · intro i l t a ha
    exact (h.entry i l t (f a) (into ha)).trans
      (congrArg (G t) ((p.entry i l).onSet t a ha))
  intro i l t b hb
  by_cases he : b ∈ G (origin k) '' V
  · obtain ⟨a,ha,rfl⟩ := he
    have e : a ∉ f '' U := by
      rintro ⟨u,hu,rfl⟩
      exact hb ⟨u,hu,rfl⟩
    rw [h.base t a ha,h.entry i l t a ha,p.base.off t a e,(p.entry i l).off t a e]
  exact h.off i l t b he

theorem Acts.ident (x : YObj n r M U k) : Acts (fun _ => id) x x := by
  refine ⟨fun _ _ _ => rfl,fun _ _ _ _ _ => rfl,?_⟩
  intro i l t b hb
  rw [Set.image_id] at hb
  exact (supported (x.entry i l) t b hb).trans (supported x.base t b hb).symm

theorem Acts.incl (x : YObj n r M U k) (h : U ⊆ V) : Acts (fun _ => id) x (x.incl h) :=
  ⟨fun _ _ _ => rfl,fun _ _ _ _ _ => rfl,(Acts.ident x).off⟩

variable {f : E n → E n} (h : CanPush r U V f) (hi : Set.InjOn f U)

def CanPush.tuple (x : YObj n r M U k) : YObj n r M V k :=
  (h.marked hi x).choose

theorem CanPush.spec (x : YObj n r M U k) : Pushes f x (h.tuple hi x) :=
  (h.marked hi x).choose_spec

def CanPush.zmap (M : Marks) : Model.Map (Z n r M U) (Z n r M V) where
  f := Quotient.map (fun x => h.tuple hi x) (fun x y e =>
    YObj.cls_eq.mp ((h.spec hi x).acts.respects (h.spec hi y).acts e))
  based k := by
    have trivial : Sends f (xBase n r U k) (xBase n r V k) :=
      ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩
    have hb : Pushes f (yBase n r M U k) (yBase n r M V k) :=
      ⟨trivial,fun _ _ => trivial⟩
    exact congrArg YObj.cls ((h.spec hi _).unique hb)
  pull x v := by
    induction x using Quotient.inductionOn with
    | _ y => exact congrArg YObj.cls ((h.spec hi _).unique ((h.spec hi y).pull v))

theorem CanPush.z_spec (x : YObj n r M U k) :
    ∃ y : YObj n r M V k, Pushes f x y ∧ (h.zmap hi M).f x.cls = y.cls :=
  ⟨_,h.spec hi x,rfl⟩

end HTRange.Local
