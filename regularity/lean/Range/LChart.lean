import Range.LFunction
import Range.LStatic

/-! # Static transport on the support-dependent models -/
noncomputable section
namespace HTRange
open FiniteOrderTools.Placement.Linear FiniteTransport Local
variable {n r k : ℕ} {U V W : Set (E n)} {M : Marks}

def zOpen (M : Marks) (F : OpenEquiv r U V) : Model.Map (Z n r M U) (Z n r M V) :=
  CanPush.zmap (open_push F) F.inj M

theorem zOpen_spec (F : OpenEquiv r U V) (x : YObj n r M U k) :
    ∃ y : YObj n r M V k, Pushes F.f x y ∧ (zOpen M F).f x.cls = y.cls :=
  CanPush.z_spec (open_push F) F.inj x

theorem zOpen_inv (M : Marks) (F : OpenEquiv r U V) (x : ZObj n r M U k) :
    (zOpen M F.symm).f ((zOpen M F).f x) = x := by
  induction x using Quotient.inductionOn with
  | _ x =>
    obtain ⟨y,hy,ey⟩ := zOpen_spec F x
    obtain ⟨z,hz,ez⟩ := zOpen_spec F.symm y
    erw [ey,ez]
    exact ((hz.acts.comp hy F.into).congr (G := fun _ => id)
      (fun _ _ ha => F.left ha)).unique (Acts.ident x)

def zChart (hr : 1 ≤ r) (M : Marks) (F : ChartOn r Unit U)
    (into : Set.MapsTo (F.f ()) U V) : Model.Map (Z n r M U) (Z n r M V) :=
  CanPush.zmap (chart_push hr F into) (F.inj ()) M

theorem zChart_spec (hr : 1 ≤ r) (F : ChartOn r Unit U)
    (into : Set.MapsTo (F.f ()) U V) (x : YObj n r M U k) :
    ∃ y : YObj n r M V k, Pushes (F.f ()) x y ∧ (zChart hr M F into).f x.cls = y.cls :=
  CanPush.z_spec (chart_push hr F into) (F.inj ()) x

theorem zChart_comp (hr : 1 ≤ r) (F : ChartOn r Unit U) (hf : Set.MapsTo (F.f ()) U V)
    (G : ChartOn r Unit V) (hg : Set.MapsTo (G.f ()) V W)
    (H : ChartOn r Unit U) (hh : Set.MapsTo (H.f ()) U W)
    (he : ∀ a ∈ U, G.f () (F.f () a) = H.f () a) (x : ZObj n r M U k) :
    (zChart hr M G hg).f ((zChart hr M F hf).f x) = (zChart hr M H hh).f x := by
  induction x using Quotient.inductionOn with
  | _ x =>
    obtain ⟨y,hy,ey⟩ := zChart_spec hr F hf x
    obtain ⟨z,hz,ez⟩ := zChart_spec hr G hg y
    obtain ⟨w,hw,ew⟩ := zChart_spec hr H hh x
    erw [ey,ez,ew]
    exact ((hz.acts.comp hy hf).congr (G := fun _ => H.f ()) (fun _ => he)).unique hw.acts

theorem zChart_id (hr : 1 ≤ r) (F : ChartOn r Unit U) (hf : Set.MapsTo (F.f ()) U U)
    (he : ∀ a ∈ U, F.f () a = a) (x : ZObj n r M U k) :
    (zChart hr M F hf).f x = x := by
  induction x using Quotient.inductionOn with
  | _ x =>
    obtain ⟨y,hy,ey⟩ := zChart_spec hr F hf x
    exact ey.trans ((hy.acts.congr (G := fun _ => id) (fun _ => he)).unique (Acts.ident x))

theorem zChart_incl (hr : 1 ≤ r) (F : ChartOn r Unit U) (hf : Set.MapsTo (F.f ()) U V)
    (h : U ⊆ V) (he : ∀ a ∈ U, F.f () a = a) (x : ZObj n r M U k) :
    (zChart hr M F hf).f x = (zIncl n r M h).f x := by
  induction x using Quotient.inductionOn with
  | _ x =>
    obtain ⟨y,hy,ey⟩ := zChart_spec hr F hf x
    exact ey.trans ((hy.acts.congr (G := fun _ => id) (fun _ => he)).unique (Acts.incl x h))

end HTRange
