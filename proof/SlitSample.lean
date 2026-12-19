import SlitGlobal
import ThinPlotPeriodic

/-!
# Observing a spatial germ at a parameter chosen separately in each slot

Quantification over all such choices detects equality after a single
common finite discard for the entire parameter set.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open Rapid Filter Set Real Metric AffinePlot

variable {I E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : Weight I} {w : Witness a} {n : ℕ}

theorem all_parameters [Nonempty X] {Q : I → X → Prop} :
    (∀ t : I → X, ∀ᶠ i in cofinite, Q i (t i)) ↔ ∀ᶠ i in cofinite, ∀ x, Q i x := by
  classical
  constructor
  · intro h
    have e (i) : ∃ z, Q i z → ∀ x, Q i x := by
      by_cases he : ∀ x, Q i x
      · exact ⟨Classical.arbitrary X,fun _ => he⟩
      push Not at he
      obtain ⟨z,hz⟩ := he
      exact ⟨z,fun t => (hz t).elim⟩
    choose t ht using e
    exact (h t).mono ht
  exact fun h t => h.mono (fun i hi => hi (t i))

def raw (g : ambient a E) := (ambient_out g).choose_spec.choose

lemma raw_fast (g : ambient a E) : ∃ w : Witness a, Fast w (raw g) :=
  ⟨_,(ambient_out g).choose_spec.choose_spec.choose⟩

lemma raw_eq (g : ambient a E) : germ (raw g) = g.val :=
  congrArg Subtype.val (ambient_out g).choose_spec.choose_spec.choose_spec.symm

def Describes (g : ambient a E) (f : I → E → E) :=
  ∀ᶠ i in cofinite, ∀ z, raw g i z = f i z

variable {g h : ambient a E} {f u : I → E → E} {x : I → Equiv.Perm E}

lemma describes (g : ambient a E) : Describes g (fun i z => raw g i z) :=
  Eventually.of_forall (fun _ _ => rfl)

lemma Describes.ofFast (hx : Fast w x) : Describes hx.classOf (fun i z => x i z) := by
  have e : raw hx.classOf =ᶠ[cofinite] x := germ_eq.mp (raw_eq _)
  exact e.mono fun i hi z => by rw [hi]

lemma Describes.one (a : Weight I) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Describes (1 : ambient a E) (fun _ z => z) := by
  have e : raw (1 : ambient a E) =ᶠ[cofinite] (1:I → Equiv.Perm E) :=
    germ_eq.mp (raw_eq _)
  exact e.mono fun i hi z => by rw [hi];rfl

lemma Describes.unique (hf : Describes g f) (hu : Describes h f) : g = h := by
  apply Subtype.ext
  rw [← raw_eq g,← raw_eq h,germ_eq]
  filter_upwards [hf,hu] with i hi hj
  exact Equiv.ext fun z => (hi z).trans (hj z).symm

lemma Describes.congr (hf : Describes g f) (he : ∀ᶠ i in cofinite, ∀ z, f i z = u i z) :
    Describes g u := by
  filter_upwards [hf,he] with i hi hj
  exact fun z => (hi z).trans (hj z)

lemma raw_mul (g h : ambient a E) :
    raw (g*h) =ᶠ[cofinite] raw g * raw h := by
  rw [← germ_eq,map_mul,raw_eq,raw_eq,raw_eq]
  rfl

lemma raw_inv (g : ambient a E) :
    raw g⁻¹ =ᶠ[cofinite] (raw g)⁻¹ := by
  rw [← germ_eq,map_inv,raw_eq,raw_eq]
  rfl

lemma Describes.mul (hf : Describes g f) (hu : Describes h u) :
    Describes (g*h) (fun i z => f i (u i z)) := by
  filter_upwards [hf,hu,raw_mul g h] with i hi hj hk
  intro z
  rw [hk,Pi.mul_apply,Equiv.Perm.mul_apply,hj,hi]

lemma Describes.realize [CompleteSpace E] (h : Field w (fun i z => f i z - z)) :
    ∃ g : ambient a E, Describes g f := by
  obtain ⟨x,hx,he⟩ := Analysis.realize h
  refine ⟨hx.classOf,(ofFast hx).congr ?_⟩
  filter_upwards [he] with i hi
  intro z
  rw [hi,add_sub_cancel]

abbrev Choice (I : Type) (n : ℕ) := I → Point n

theorem observe [CompleteSpace E] {v : I → Point n → E → E}
    (h : Extension w (fun i t z => v i t z - z)) (t : Choice I n) :
    ∃ g : ambient a E, Describes g (fun i => v i (t i)) := by
  obtain ⟨u,hu,he⟩ := h
  have hs := hu.slice (fun i => (t i).val)
  obtain ⟨x,hx,hg⟩ := Analysis.realize hs
  refine ⟨hx.classOf,(Describes.ofFast hx).congr ?_⟩
  filter_upwards [he,hg] with i hi hj
  intro z
  rw [hj,hi,add_sub_cancel]

end HaefligerThurston.ThinArray.Slit
