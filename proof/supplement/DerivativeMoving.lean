import DerivativeCell

/-!
# Transferring disk fillings from one fiber to a moving base

Over a disk choose paths to the vertex. At the attaching sphere,
join the given paths to these chosen paths. A disk filling in the
vertex fiber gives the first cap of a second prism, valued in the
contractible space of paths ending at the vertex. Read its lift at
time zero. The boundary paths are then the original paths pointwise.
-/
noncomputable section
namespace HaefligerThurston.DerivativeLift
open scoped Topology unitInterval
open Cells
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {v : Y} {j d : ℕ} {f : X → Y}

abbrev Total (f : X → Y) := {z : X × C(I,Y) // z.2 0 = f z.1}
abbrev Fiber (f : X → Y) (v : Y) :=
  {z : X × C(I,Y) // z.2 0 = f z.1 ∧ z.2 1 = v}

def finish (f : X → Y) (z : Total f) : Y := z.val.2 1

lemma finish_cont (f : X → Y) : Continuous (finish f) :=
  continuous_subtype_val.snd.eval continuous_const

def beginAt (v : Y) : C(Ending v,Y) :=
  ⟨fun p => p.val 0,continuous_subtype_val.eval continuous_const⟩

def fromSide (a : C(Skin j,Total f)) (b : C(Cell j,Y))
    (e : ∀ t, finish f (a t) = b (inc j t)) (t : Skin j) :
    Path (f (a t).val.1) (b (inc j t)) :=
  ⟨(a t).val.2,(a t).property,e t⟩

lemma fromSide_cont (a : C(Skin j,Total f)) (b : C(Cell j,Y))
    (e : ∀ t, finish f (a t) = b (inc j t)) :
    Continuous (fun c : Skin j × I => fromSide a b e c.1 c.2) :=
  (a.continuous.comp continuous_fst).subtype_val.snd.eval continuous_snd

def asEnding (v : Y) (z : Fiber f v) : Ending v := ⟨z.val.2,z.property.2⟩

lemma asEnding_cont (f : X → Y) (v : Y) : Continuous (asEnding (f:=f) v) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.snd

set_option maxHeartbeats 1200000 in
theorem moving (hv : ∀ y, Joined y v) (hf : Fills (fun _ : Fiber f v => ()) d) :
    Fills (finish f) d := by
  intro k hk b a e
  obtain ⟨w⟩ := hv (b (center k))
  let q := towards b w
  have cq := towards_cont b w
  let p := fromSide a b e
  let r := fun s : Skin k => q (inc k s)
  have cp := fromSide_cont a b e
  have cr : Continuous (fun c : Skin k × I => r c.1 c.2) :=
    cq.comp (((inc k).continuous.comp continuous_fst).prodMk continuous_snd)
  let outer : C(Skin k,Fiber f v) :=
    ⟨fun s => ⟨((a s).val.1,(joined (p s) (r s)).val),
      ((p s).trans (r s)).source,(joined (p s) (r s)).property⟩,by
        apply Continuous.subtype_mk
        exact a.continuous.subtype_val.fst.prodMk (joined_cont p r cp cr).subtype_val⟩
  obtain ⟨u,hu,_⟩ := hf k hk (ContinuousMap.const _ ()) outer (fun _ => rfl)
  let front : C(Cell k,Ending v) := ⟨fun x => asEnding v (u x),
    (asEnding_cont f v).comp u.continuous⟩
  let back : C(Cell k,Ending v) := ⟨fun x => ⟨(q x).toContinuousMap,(q x).target⟩,by
    apply Continuous.subtype_mk
    exact ContinuousMap.continuous_of_continuous_uncurry _ cq⟩
  let side : C(Skin k,C(I,Ending v)) := ⟨fun s => slide (p s) (r s),slide_cont p r cp cr⟩
  let caps : C(Cell k,Ending v × Ending v) :=
    ⟨fun x => (front x,back x),front.continuous.prodMk back.continuous⟩
  have meet (s : Skin k) : endpoints (side s) = caps (inc k s) := by
    apply Prod.ext
    · exact (slide_start (p s) (r s)).trans (congrArg (asEnding v) (hu s).symm)
    exact slide_end (p s) (r s)
  obtain ⟨H,hH,hends⟩ := endpoint_prism v k k le_rfl caps side meet
  let P : C(Cell k,C(I,Y)) :=
    ⟨fun x => (beginAt v).comp (H x),
      ContinuousMap.continuous_of_continuous_uncurry _ ((beginAt v).continuous.comp
        (H.continuous.comp continuous_fst |>.eval continuous_snd))⟩
  have start (x : Cell k) : P x 0 = f (u x).val.1 :=
    (congrArg (beginAt v) (congrArg Prod.fst (hends x))).trans (u x).property.1
  let lift : C(Cell k,Total f) :=
    ⟨fun x => ⟨((u x).val.1,P x),start x⟩,by
      apply Continuous.subtype_mk
      exact u.continuous.subtype_val.fst.prodMk P.continuous⟩
  refine ⟨lift,?_,?_⟩
  · intro s
    apply Subtype.ext
    refine Prod.ext (congrArg (fun z : Fiber f v => z.val.1) (hu s)) ?_
    apply ContinuousMap.ext
    intro t
    exact (congrArg (fun c : C(I,Ending v) => beginAt v (c t)) (hH s)).trans
      (slide_begin (p s) (r s) t)
  intro x
  exact (congrArg (beginAt v) (congrArg Prod.snd (hends x))).trans (q x).source

end HaefligerThurston.DerivativeLift
