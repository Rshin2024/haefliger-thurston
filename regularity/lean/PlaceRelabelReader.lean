import PlaceRelabelDomain

/-!
# A compatible pair of chart readers induces the same placement

The comparison is on actual projected homology, and does not require
the larger chain in the application to fit its chart at every slot.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear.Relabel
open Rapid ThinArray AffinePlot Set Filter Real Refinement

variable {I J S D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {a : Weight I} {b : Weight J} {B : Plan I S} {C : Plan J S}
  {N : Model} {n p : ℕ} (f : Relabel a b)

def Compatible (g : Reader B a D P N) (h : Reader C b D P N) : Prop :=
  ∀ {K L : ℝ} {m : ℕ} (hk : 1 ≤ K) (hl : 1 ≤ L)
    (σ : Resident B a D P K m) (τ : Resident C b D P L m),
    f.simplex σ.family = τ.family → g.read hk σ = h.read hl τ

lemma compatible_value {g : Reader B a D P N} {h : Reader C b D P N}
    (e : f.Compatible g h) (hs : Window b C.radius)
    (x : Simplex a ℝ (D × P) n) (hx : Fits (f.commonRadius B.radius C.radius) x) :
    g.value x = h.value (f.simplex x) := by
  have hg := hx.mono (f.left B.radius C.radius)
  have hh := f.simplex_fits hs.positive (f.right B.radius C.radius) hx
  obtain ⟨K,hK,σ,rfl⟩ := resident_exists (B:=B) hg
  obtain ⟨L,hL,τ,hτ⟩ := resident_exists (B:=C) hh
  rw [g.value_eq hK σ hg,← hτ,h.value_eq hL τ (hτ.symm ▸ hh)]
  exact e hK hL σ τ hτ.symm

lemma compatible_linear {g : Reader B a D P N} {h : Reader C b D P N}
    (e : f.Compatible g h) (hs : Window b C.radius) {z : (family a ℝ (D × P)).A}
    (hz : z ∈ (region a (D × P) (f.commonRadius B.radius C.radius)).fit n) :
    g.linear z = h.linear ((f.simultaneous ℝ (D × P)).linear z) := by
  apply eq_of_span (g:=h.linear.comp (f.simultaneous ℝ (D × P)).linear) _ hz
  rintro _ ⟨x,hx,rfl⟩
  rw [AddMonoidHom.comp_apply,Reader.linear_red,Model.Map.linear_red,Reader.linear_red]
  exact congrArg Model.red (f.compatible_value e hs x hx)

theorem compatible_placed {g : Reader B a D P N} {h : Reader C b D P N}
    (e : f.Compatible g h) (hB : B.Suitable a) (hC : C.Suitable b)
    (low : Lower a ℝ (D × P) (p+1)) (high : Lower b ℝ (D × P) (p+1))
    (x : (slots a ℝ (D × P)).Q.H (p+1)) :
    (h.packing hC high).value ((f.projected ℝ (D × P)).map (p+1) x) =
      (g.packing hB low).value x := by
  let U := plan_window hB
  let V := plan_window hC
  let K := g.packing hB low
  let L := h.packing hC high
  obtain ⟨z,rfl⟩ := ready (f.window U V) low x
  rw [Assembly.ChainMap.map_cls,f.project_sent V]
  refine (L.fitting_cycle (f.sent V z)).trans (Eq.trans ?_ (K.fitting_cycle (f.original z)).symm)
  exact congrArg (N.complex.cls (p+1))
    (Subtype.ext (f.compatible_linear e V z.property.1).symm)

end HaefligerThurston.Placement.Linear.Relabel
