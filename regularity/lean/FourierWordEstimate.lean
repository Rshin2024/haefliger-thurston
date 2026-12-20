import FourierFlowEstimate
/-!
# Growth of all spatial derivatives of an actual output word

A raw map contributes its gauge at the same spatial order. Each generated
letter contributes the single-frequency-scale factor H^r. Passing from
a product lift to the unique small lift cannot increase this bound.
-/
noncomputable section
namespace HaefligerThurston.Fourier
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open scoped Topology ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n k r : ℕ} {A B : ℝ}
    {G : Type} [Monoid G] (π : Projection ι G) {g : G} {f : Lifts ι}

omit [DecidableEq ι] in
lemma Projection.selected_gauge (hp : π.ρ (π.selected g) = g) (hs : SmallLift (π.selected g))
    (hf : π.ρ f = g) (r : ℕ) : torusGauge (π.selected g) r ≤ torusGauge f r := by
  by_cases h : torusGauge f r ≤ 1/4
  · have hl : SmallLift f := fun x => ((Tame.size f r x).value).trans h
    rw [π.selected_eq hl hf]
  obtain ⟨v,hv⟩ := π.deck (π.selected g) f (hp.trans hf.symm)
  have he : AffinePlot.Sheets.displacement (π.selected g) =
      fun x => v.val + AffinePlot.Sheets.displacement f x := by
    funext x
    rw [AffinePlot.Sheets.displacement,AffinePlot.Sheets.displacement,
      Pi.sub_apply,Pi.sub_apply,hv,add_sub_assoc]
  have hd : fderiv ℝ (AffinePlot.Sheets.displacement (π.selected g)) =
      fderiv ℝ (AffinePlot.Sheets.displacement f) := by
    rw [he]
    funext x
    exact (((regular f).smooth.differentiable (by simp) x).hasFDerivAt.const_add v.val).fderiv
  apply torusGauge_le
  intro x i hi
  cases i with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (hs x).trans (le_of_not_ge h)
  | succ i =>
    rw [←norm_iteratedFDeriv_fderiv,hd,norm_iteratedFDeriv_fderiv]
    exact Tame.size f r x _ hi

def InputBound (raw : Set G) (r : ℕ) (A B : ℝ) :=
  ∀ g ∈ raw, ∃ f : Lifts ι, π.ρ f = g ∧ torusGauge f 1 ≤ A ∧ torusGauge f r ≤ B

omit [DecidableEq ι] in
lemma lifts_word (l : List G)
    (h : ∀ g ∈ l, ∃ f : Lifts ι, π.ρ f = g ∧ torusGauge f 1 ≤ A ∧ torusGauge f r ≤ B) :
    ∃ w : List (Lifts ι), w.length = l.length ∧ π.ρ w.prod = l.prod ∧
      ∀ f ∈ w, torusGauge f 1 ≤ A ∧ torusGauge f r ≤ B := by
  induction l with
  | nil => exact ⟨[],rfl,map_one π.ρ,fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons g l ih =>
    obtain ⟨f,hf,hg⟩ := h g (List.mem_cons_self ..)
    obtain ⟨w,hw,hp,hb⟩ := ih (fun a ha => h a (List.mem_cons_of_mem g ha))
    refine ⟨f::w,by simp [hw],by rw [List.prod_cons,List.prod_cons,map_mul,hf,hp],?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|h'
    · exact hg
    · exact hb _ h'

namespace Schedule
variable [Nonempty ι] (s : Schedule ι H n) {raw : Set G}

lemma letter_gauge (e : s.Live k) (hb : 0≤B) (hi : InputBound π raw r A B)
    (w : s.Letter π raw k g) :
    ∃ f : Lifts ι, π.ρ f = g ∧ torusGauge f 1 ≤ max 3 A ∧ torusGauge f r ≤ B+s.flowBound k r := by
  rcases w with h|⟨x,h,_,rfl⟩
  · obtain ⟨f,hf,h₁,h₂⟩ := hi g h
    exact ⟨_,hf,h₁.trans (le_max_right _ _),h₂.trans (le_add_of_nonneg_right (s.flowBound_nn _ _))⟩
  exact ⟨flow s.t x,rfl,(s.generated_low e h).trans (le_max_left _ _),
    (s.generated_high e h r).trans (le_add_of_nonneg_left hb)⟩

def wordBound (k r : ℕ) (A B : ℝ) :=
  Tame.fee r (max 3 A) (2^k) * (B+s.flowBound k (r+1))

theorem word_gauge (e : s.Live k) (hb : 0≤B) (hi : InputBound π raw (r+1) A B)
    (w : s.Word π raw k g) (v : s.Principal π (k+1) g) :
    torusGauge (π.selected g) (r+1) ≤ s.wordBound k r A B := by
  obtain ⟨l,hl,ha,hp⟩ := w
  obtain ⟨q,hq,hρ,h⟩ := lifts_word π l (fun a hv => s.letter_gauge π e hb hi (ha a hv))
  have eh := π.selected_gauge v.projects v.small (hρ.trans hp) (r+1)
  exact eh.trans (Tame.word (by positivity) (add_nonneg hb (s.flowBound_nn _ _)) q h (hq.le.trans hl))

end Schedule
end HaefligerThurston.Fourier
