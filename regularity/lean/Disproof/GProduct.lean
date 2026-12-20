import FiniteDirect.StripProduct

/-!
# Products in the first possible homology degree

The defect after the lower-degree homotopy is closed on each generator.
Sweeping the universal vertex labels to zero preserves its first projection.
After evaluation, the second coordinate is based at the unique vertex.
-/
noncomputable section
namespace HTNegative.Reverse
open FiniteOrderTools Strip
open FiniteOrderTools.Strip.Product

private def keepFirst (D : Obj) {E : Obj} (b : E.simplex 0) :
    Strip.Map (D.prod E) (D.prod E) :=
  (Strip.Map.left D b).comp (Strip.Map.first D E)

private lemma keepFirst_natural {D E F : Obj} {k : ℕ} (f : Strip.Map E F)
    (b : E.simplex 0) (c : F.simplex 0) (hc : f.app b = c)
    (z : (D.prod E).Ch k) :
    (Strip.Map.along D f).push k ((keepFirst D b).push k z) =
      (keepFirst D c).push k ((Strip.Map.along D f).push k z) := by
  rw [← Strip.Map.push_comp, ← Strip.Map.push_comp]
  apply Strip.Map.push_congr
  intro x
  exact Prod.ext rfl ((f.natural (fun _ : V k => 0) b).trans
    (congrArg (fun a => F.base a k) hc))

private lemma sweep_defect {D E : Obj} {m : ℕ} {a : D.simplex 0}
    (S : Step a m) (b : E.simplex 0) (hb : ∀ y, y = b)
    (z : (D.prod E).Ch (m+1)) :
    ∃ w : (D.prod E).Ch (m+2), (D.prod E).d (m+1) w =
      (keepFirst D b).push _ (defect a S.K E z) - defect a S.K E z := by
  let T := Obj.tuples (V (m+1))
  let v : T.simplex 0 := fun _ => 0
  have trial (x : D.simplex (m+1)) :=
    Movie.to_map (Strip.Map.flatten D (0 : V (m+1))) (keepFirst D v)
      (defect a S.K T (universal x)) (S.closed T (universal x))
      (fun _ _ => ⟨rfl,rfl⟩)
  choose W hW using trial
  refine ⟨extend (X := D) (n := m+1) W E z, ?_⟩
  have h := Obj.on_support
    (((D.prod E).d (m+1)).comp (extend (X := D) (n := m+1) W E))
    (((keepFirst D b).push (m+1)).comp (defect a S.K E) - defect a S.K E) z
  simp only [LinearMap.comp_apply, LinearMap.sub_apply] at h
  apply h
  intro p _
  have ev : (Strip.Map.along D (Strip.Map.read p.2)).push _ (universal p.1) =
      (D.prod E).gen p := Strip.Map.specialize p.1 p.2
  rw [extend_gen, Strip.Map.d_push, hW, map_sub,
    keepFirst_natural (Strip.Map.read p.2) v b (hb _),
    ← S.natural_defect, ev]

/-- Split a product cycle one degree beyond the given filling range of the first factor. -/
theorem product_split {D E : Obj} {m : ℕ} (a : D.simplex 0) (b : E.simplex 0)
    (ha : ∀ x, x = a) (hb : ∀ y, y = b) (hd : Acyclic D m)
    (z : (D.prod E).Ch (m+1)) (hz : (D.prod E).d m z = 0) :
    ∃ w : (D.prod E).Ch (m+2), (D.prod E).d (m+1) w =
      z - (Strip.Map.right a E).push _ ((Strip.Map.second D E).push _ z) -
        (Strip.Map.left D b).push _ ((Strip.Map.first D E).push _ z) := by
  obtain ⟨S⟩ := steps hd ha le_rfl
  obtain ⟨w,hw⟩ := sweep_defect S b hb z
  obtain ⟨v,hv⟩ := Strip.Map.constant_cycle (Y := D.prod E) (a,b) hz
  have hconst : (keepFirst D b).push (m+1) ((Strip.Map.pin a E).push (m+1) z) =
      (Strip.Map.constant (D.prod E) (Y := D.prod E) (a,b)).push (m+1) z := by
    rw [← Strip.Map.push_comp]
    exact Strip.Map.push_congr (fun _ => rfl) z
  refine ⟨-w - v, ?_⟩
  rw [map_sub, map_neg, hw, hv, defect_apply, hz, map_zero, sub_zero, map_sub, hconst,
    Strip.Map.pin, keepFirst, Strip.Map.push_comp, Strip.Map.push_comp]
  abel

end HTNegative.Reverse
