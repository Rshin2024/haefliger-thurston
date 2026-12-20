import ThinScaleFrame
import ThinInternalTranslation

/-!
# Composition of changes of frame on actual and projected cycles

Only the particular slotwise transformations are composed. Their
intermediate images of large balls need not be bounded uniformly.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal
open Rapid Set Filter AffinePlot Placement.Linear

variable {I E D P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {a : Weight I} {p : ℕ} {φ ψ : I → Spatial (D × P)}

lemma Spatial.after_linear (F G : Spatial E) (z : (ordinary E).A) :
    (F.after G).ordinaryMap.linear z = F.ordinaryMap.linear (G.ordinaryMap.linear z) := by
  apply Model.on_gen (g:=F.ordinaryMap.linear.comp G.ordinaryMap.linear)
  intro n x
  rw [AddMonoidHom.comp_apply,Model.Map.linear_gen,Model.Map.linear_gen,Model.Map.linear_gen]
  apply congrArg Model.gen
  apply Plot.ext
  intro t
  apply Subtype.ext
  apply Equiv.ext
  intro y
  rfl

def Stable (a : Weight I) (p : ℕ) (φ : I → Spatial (D × P)) : Prop :=
  ∃ f : Model.Map (family a D P) (family a D P),
    (∀ i z, (Placement.Linear.evaluate a D P i).linear (f.linear z) =
      (φ i).ordinaryMap.linear ((Placement.Linear.evaluate a D P i).linear z)) ∧
    ∀ z, f.chain.map p z = z

lemma Motion.stable (g : Motion a φ) (h : ∀ z, g.simplices.chain.map p z = z) :
    Stable a p φ := ⟨_,g.slot_chain,h⟩

namespace Stable

theorem after (h : Stable a p φ) (k : Stable a p ψ) :
    Stable a p (fun i => (φ i).after (ψ i)) := by
  obtain ⟨f,hf,ef⟩ := h
  obtain ⟨g,hg,eg⟩ := k
  refine ⟨f.comp g,?_,?_⟩
  · intro i z
    dsimp only
    rw [Model.Map.comp_linear,hf,hg,Spatial.after_linear]
  intro z
  have he : (f.comp g).chain = f.chain.comp g.chain := by
    have h₀ : (f.comp g).linear = f.linear.comp g.linear :=
      AddMonoidHom.ext (fun _ => Model.Map.comp_linear _ _ _)
    unfold Model.Map.chain Assembly.ChainMap.comp
    congr
  rw [he,Assembly.ChainMap.comp_map,ef,eg]

theorem congr (h : Stable a p φ) (he : ∀ i z, (φ i).perm z = (ψ i).perm z) : Stable a p ψ := by
  have e : φ = ψ := funext (fun i => Spatial.ext (Equiv.ext (he i)))
  rwa [← e]

variable {Y : Type} [AddCommGroup Y] {Z : Assembly.Complex Y}

def projected (h : Stable a p φ) : Assembly.ChainMap (slots a D P).Q (slots a D P).Q where
  f := Assembly.coord (fun i => (φ i).ordinaryMap.linear)
  grade := by
    obtain ⟨f,hf,_⟩ := h
    rintro n _ ⟨z,hz,rfl⟩
    exact ⟨_,f.grade hz,funext fun i => hf i z⟩
  commute _ z _ := funext fun i => (φ i).ordinaryMap.commute (z i)

lemma projected_at (h : Stable a p φ) (z : I → (ordinary (D × P)).A) (i : I) :
    h.projected.f z i = (φ i).ordinaryMap.linear (z i) := rfl

theorem project_identity (h : Stable a p φ) (z : (slots a D P).Q.H p) :
    h.projected.map p z = z := by
  obtain ⟨x,rfl⟩ := (slots a D P).project_surjective p z
  obtain ⟨f,hf,ef⟩ := h
  apply Eq.trans _ (congrArg ((slots a D P).project.map p) (ef x))
  obtain ⟨v,rfl⟩ := (family a D P).complex.cls_surj p x
  simp only [Assembly.ChainMap.map_cls]
  exact congrArg ((slots a D P).Q.cls p) (Subtype.ext (funext fun i => (hf i v.val).symm))

theorem placed (h : Stable a p φ) (K : Assembly.Packing (slots a D P) Z p)
    (x : (slots a D P).Q.H p) : K.value (h.projected.map p x) = K.value x :=
  congrArg K.value (h.project_identity x)

theorem placed_cycles (h : Stable a p φ) (K : Assembly.Packing (slots a D P) Z p)
    (x y : (slots a D P).Q.cycles p)
    (he : ∀ i, y.val i = (φ i).ordinaryMap.linear (x.val i)) :
    K.value ((slots a D P).Q.cls p y) = K.value ((slots a D P).Q.cls p x) := by
  have hy : y = h.projected.cyc p x := Subtype.ext (funext he)
  rw [hy,← Assembly.ChainMap.map_cls,h.placed K]

end Stable

namespace Direction

variable (V : Direction a D) {d : I → ℝ} (h : Positive a d)
  (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

theorem stable (low : ∀ b : Weight I, Lower b D P (p+1)) : Stable a (p+1) (V.scale h P) :=
  (V.motion h P).stable ((V.motion h P).smooth_transport low (V.reachable h P)
    (V.transportable h P))

theorem stable_two : Stable a 2 (V.scale h P) := V.stable h P (fun b => below_two b D P)

end Direction
end HaefligerThurston.ThinArray.Internal
