import Range.LRestrict
import Range.LMove
import Range.GChart
import Range.RShuffle

/-! Moving chart evaluations on the marked exterior quotient.
A lower parameter face first copies the source by a static chart. On
the target it erases unused child regions before inclusion. -/
noncomputable section
namespace HTRange.R
open FiniteTransport Critical.Component FiniteOrderTools.Placement.Linear

variable {n r k l m : ℕ} {M : Marks} {K K' V V' W : Set (E n)}

/-- After the static copy, the moved marked tuple still realizes the
parent chart on the selected part of the child's carrier. -/
theorem restrict_face_acts
    {F G : Δ k → E n → E n} {f : E n → E n}
    {x : YObj n r M K k} {x' : YObj n r M K' k} {y : YObj n r M V' k}
    (hf : Set.MapsTo f K K') (eq : ∀ t a, a ∈ K → F t a = G t (f a))
    (hs : Split V' W) (hw : Set.MapsTo (F (origin k)) K W)
    (hx : Local.Pushes f x x') (hy : Local.Acts G x' y) :
    Local.Acts F x (y.restrict hs) := by
  constructor
  · intro t a ha
    rw [YObj.restrict_base, XObj.restrict_in _ hs t (hw ha), eq _ _ ha,
      hy.base t _ (hf ha), hx.base.onSet t a ha, eq t _ ((Local.supported x.base t).maps ha)]
  · intro i j t a ha
    rw [YObj.restrict_entry, XObj.restrict_in _ hs t (hw ha), eq _ _ ha,
      hy.entry i j t _ (hf ha), (hx.entry i j).onSet t a ha,
      eq t _ ((Local.supported (x.entry i j) t).maps ha)]
  · intro i j t b hb
    rw [YObj.restrict_base, YObj.restrict_entry]
    by_cases h : b ∈ W
    · rw [XObj.restrict_in _ hs t h, XObj.restrict_in _ hs t h]
      by_cases e : b ∈ G (origin k) '' K'
      · obtain ⟨a, ha, rfl⟩ := e
        have hne : a ∉ f '' K := by
          rintro ⟨z,hz,rfl⟩
          exact hb ⟨z,hz,eq _ _ hz⟩
        rw [hy.entry i j t a ha, hy.base t a ha, (hx.entry i j).off t a hne,
          hx.base.off t a hne]
      exact hy.off i j t b e
    rw [XObj.restrict_out _ hs t h, XObj.restrict_out _ hs t h]

/-- A rule on representatives determines all shuffle outputs. -/
def Shuffler.Tracks (S : Shuffler (Z n r M K) (Z n r M V) k)
    (F : ChartOn r (Δ k) K) : Prop :=
  ∀ ⦃j : ℕ⦄ (u : Fin (j+1) → Fin (k+1)) (x : YObj n r M K j),
    ∃ y : YObj n r M V j, Local.Acts (fun t => F.f (stdSimplex.map u t)) x y ∧
      S.run u x.cls = y.cls

namespace Shuffler.Tracks

variable {S : Shuffler (Z n r M K) (Z n r M V) k} {F : ChartOn r (Δ k) K}

theorem keep {U : Set (E n)} (hS : S.Tracks F) (a : Split K U) (b : Split V W)
    (h : ∀ t x, x ∈ K → (F.f t x ∈ W ↔ x ∈ U)) (z : (Z n r M K).A) :
    (zKeep n r M b).linear (S.eval z) = S.eval ((zKeep n r M a).linear z) := by
  refine S.natural S (zKeep n r M a) (zKeep n r M b) ?_ z
  intro j u x
  induction x using Quotient.inductionOn with
  | _ x =>
    obtain ⟨y, hy, ey⟩ := hS u x
    obtain ⟨v, hv, ev⟩ := hS u ((x.restrict a).incl a.sub)
    change (zKeep n r M b).f (S.run u x.cls) = S.run u ((x.restrict a).incl a.sub).cls
    rw [ey, ev]
    exact (hy.keep_eq a b (h _) hv).symm

/-- Only the used child regions are included in the parent. -/
theorem face (hS : S.Tracks F)
    {T : Shuffler (Z n r M K') (Z n r M V') l} {G : ChartOn r (Δ l) K'}
    (hT : T.Tracks G) (u : Fin (l+1) → Fin (k+1))
    (C : Model.Map (Z n r M K) (Z n r M K')) {f : E n → E n}
    (hf : Set.MapsTo f K K')
    (hC : ∀ {j : ℕ} (x : YObj n r M K j), ∃ x' : YObj n r M K' j,
      Local.Pushes f x x' ∧ C.f x.cls = x'.cls)
    (hs : Split V' W) (sub : W ⊆ V)
    (htrack : ∀ t, Set.MapsTo (F.f (stdSimplex.map u t)) K W)
    (eq : ∀ t x, x ∈ K → F.f (stdSimplex.map u t) x = G.f t (f x))
    (z : (Z n r M K).A) :
    (S.restrict u).eval z =
      ((zIncl n r M sub).comp (zRestrict n r M hs)).linear (T.eval (C.linear z)) := by
  refine S.facets u T C ((zIncl n r M sub).comp (zRestrict n r M hs)) ?_ z
  intro j v x
  induction x using Quotient.inductionOn with
  | _ x =>
    obtain ⟨x', hx', ex⟩ := hC x
    obtain ⟨y, hy, ey⟩ := hS (u ∘ v) x
    obtain ⟨y', hy', ey'⟩ := hT v x'
    change S.run (u ∘ v) x.cls =
      ((zIncl n r M sub).comp (zRestrict n r M hs)).f (T.run v (C.f x.cls))
    rw [ex, ey, ey']
    change y.cls = ((y'.restrict hs).incl sub).cls
    apply hy.unique
    have ha : ∀ t x, x ∈ K →
        F.f (stdSimplex.map (u ∘ v) t) x = G.f (stdSimplex.map v t) (f x) := by
      intro t x hx
      simpa only [stdSimplex.map_comp_apply] using eq (stdSimplex.map v t) x hx
    have hw : Set.MapsTo (F.f (stdSimplex.map (u ∘ v) (origin j))) K W := by
      simpa only [stdSimplex.map_comp_apply] using htrack (stdSimplex.map v (origin j))
    have he := restrict_face_acts (F := fun t => F.f (stdSimplex.map (u ∘ v) t))
      hf ha hs hw hx' hy'
    exact ⟨he.base, he.entry, he.off⟩

variable {S₀ : Shuffler (Z n r M K) (Z n r M V) 0} {F₀ : ChartOn r (Δ 0) K}

/-- Agreement on the carrier suffices for comparison with a static chart. -/
theorem fixed (hS : S₀.Tracks F₀) (C : Model.Map (Z n r M K) (Z n r M V))
    {f : E n → E n}
    (hC : ∀ {j : ℕ} (x : YObj n r M K j), ∃ y : YObj n r M V j,
      Local.Pushes f x y ∧ C.f x.cls = y.cls)
    (eq : ∀ t x, x ∈ K → F₀.f t x = f x)
    {z : (Z n r M K).A} (hz : z ∈ (Z n r M K).grade m) :
    S₀.eval z = C.linear z := by
  refine S₀.static_eq C ?_ hz
  intro j u x
  induction x using Quotient.inductionOn with
  | _ x =>
    obtain ⟨y, hy, ey⟩ := hS u x
    obtain ⟨y', hy', ey'⟩ := hC x
    change S₀.run u x.cls = C.f x.cls
    rw [ey, ey']
    apply hy.unique
    constructor
    · intro t a ha
      rw [eq _ _ ha, hy'.base.onSet t a ha, eq _ _ ((Local.supported x.base t).maps ha)]
    · intro i l t a ha
      rw [eq _ _ ha, (hy'.entry i l).onSet t a ha,
        eq _ _ ((Local.supported (x.entry i l) t).maps ha)]
    · intro i l t b hb
      have hne : b ∉ f '' K := by
        rintro ⟨a,ha,rfl⟩
        exact hb ⟨a,ha,eq _ a ha⟩
      exact hy'.acts.off i l t b hne

theorem vertex (hS : S₀.Tracks F₀) (sub : K ⊆ V)
    (eq : ∀ t x, x ∈ K → F₀.f t x = x)
    {z : (Z n r M K).A} (hz : z ∈ (Z n r M K).grade m) :
    S₀.eval z = (zIncl n r M sub).linear z := by
  refine hS.fixed (zIncl n r M sub) (f := id) ?_ eq hz
  intro j x
  have hs (a : XObj n r K j) : Local.Sends id a (a.incl sub) := by
    refine ⟨fun _ _ _ => rfl, ?_⟩
    intro t b hb
    exact Local.supported a t b (fun h => hb ⟨b, h, rfl⟩)
  exact ⟨x.incl sub, ⟨hs x.base, fun i l => hs (x.entry i l)⟩, rfl⟩

end Shuffler.Tracks
private def moveAlong (F : ChartOn r (Δ k) K) (u : Fin (m+1) → Fin (k+1)) :
    ChartOn r (Δ m) K :=
  Geo.precomp F (stdSimplex.map u) (stdSimplex.continuous_map u)

/-- Evaluate the chart at parameters read from the first projection of each shuffle. -/
def moveShuffle (M : Marks) (hr : 1 ≤ r) (hK : IsCompact K) (hV : IsOpen V)
    (F : ChartOn r (Δ k) K) (into : ∀ t, Set.MapsTo (F.f t) K V) :
    Shuffler (Z n r M K) (Z n r M V) k where
  run u := move hr hK hV (moveAlong F u) (fun t => into (stdSimplex.map u t))
  based u := move_base hr hK hV (moveAlong F u) (fun t => into (stdSimplex.map u t)) M
  pull u x v := by
    refine (move_pull hr hK hV (moveAlong F u) (fun t => into (stdSimplex.map u t))
      (moveAlong F (u ∘ v)) (fun t => into (stdSimplex.map (u ∘ v) t)) v ?_ x).symm
    intro t a _
    simp only [moveAlong, Geo.precomp, stdSimplex.map_comp_apply]

theorem moveShuffle_tracks (M : Marks) (hr : 1 ≤ r) (hK : IsCompact K) (hV : IsOpen V)
    (F : ChartOn r (Δ k) K) (into : ∀ t, Set.MapsTo (F.f t) K V) :
    (moveShuffle M hr hK hV F into).Tracks F := by
  intro j u x
  exact move_spec hr hK hV (moveAlong F u) (fun t => into (stdSimplex.map u t)) x

theorem moveShuffle_keep (M : Marks) (hr : 1 ≤ r) (hK : IsCompact K) (hV : IsOpen V)
    (F : ChartOn r (Δ k) K) (into : ∀ t, Set.MapsTo (F.f t) K V)
    {U : Set (E n)} (a : Split K U) (b : Split V W)
    (h : ∀ t x, x ∈ K → (F.f t x ∈ W ↔ x ∈ U)) (z : (Z n r M K).A) :
    (zKeep n r M b).linear ((moveShuffle M hr hK hV F into).eval z) =
      (moveShuffle M hr hK hV F into).eval ((zKeep n r M a).linear z) :=
  (moveShuffle_tracks M hr hK hV F into).keep a b h z

theorem moveShuffle_face (M : Marks) (hr : 1 ≤ r) (hK : IsCompact K) (hV : IsOpen V)
    (F : ChartOn r (Δ k) K) (into : ∀ t, Set.MapsTo (F.f t) K V)
    (hK' : IsCompact K') (hV' : IsOpen V')
    (G : ChartOn r (Δ l) K') (into' : ∀ t, Set.MapsTo (G.f t) K' V')
    (u : Fin (l+1) → Fin (k+1))
    (f : ChartOn r Unit K) (hf : Set.MapsTo (f.f ()) K K')
    (hs : Split V' W) (sub : W ⊆ V)
    (htrack : ∀ t, Set.MapsTo (F.f (stdSimplex.map u t)) K W)
    (eq : ∀ t x, x ∈ K → F.f (stdSimplex.map u t) x = G.f t (f.f () x))
    (z : (Z n r M K).A) :
    ((moveShuffle M hr hK hV F into).restrict u).eval z =
      ((zIncl n r M sub).comp (zRestrict n r M hs)).linear
        ((moveShuffle M hr hK' hV' G into').eval ((zChart hr M f hf).linear z)) :=
  (moveShuffle_tracks M hr hK hV F into).face (moveShuffle_tracks M hr hK' hV' G into')
    u (zChart hr M f hf) hf (fun x => zChart_spec hr f hf x) hs sub htrack eq z

theorem moveShuffle_static (M : Marks) (hr : 1 ≤ r) (hK : IsCompact K) (hV : IsOpen V)
    (F : ChartOn r (Δ 0) K) (into : ∀ t, Set.MapsTo (F.f t) K V)
    (f : ChartOn r Unit K) (hf : Set.MapsTo (f.f ()) K V)
    (eq : ∀ t x, x ∈ K → F.f t x = f.f () x)
    {z : (Z n r M K).A} (hz : z ∈ (Z n r M K).grade m) :
    (moveShuffle M hr hK hV F into).eval z = (zChart hr M f hf).linear z :=
  (moveShuffle_tracks M hr hK hV F into).fixed (zChart hr M f hf)
    (fun x => zChart_spec hr f hf x) eq hz

theorem moveShuffle_vertex (M : Marks) (hr : 1 ≤ r) (hK : IsCompact K) (hV : IsOpen V)
    (F : ChartOn r (Δ 0) K) (into : ∀ t, Set.MapsTo (F.f t) K V)
    (sub : K ⊆ V) (eq : ∀ t x, x ∈ K → F.f t x = x)
    {z : (Z n r M K).A} (hz : z ∈ (Z n r M K).grade m) :
    (moveShuffle M hr hK hV F into).eval z = (zIncl n r M sub).linear z :=
  (moveShuffle_tracks M hr hK hV F into).vertex sub eq hz

end HTRange.R
