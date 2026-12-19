import FourierExtract
/-!
# From individual witnesses to a simultaneous cluster

The input witnesses need not respect the common symmetry and need not
be pairwise near at the level of the formal fields. Small differences
of the actual lifts and exact symmetries suffice. Both properties are
then recovered for the canonical assigned fields.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Schedule
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n k : ℕ}
    {G : Type} [Monoid G] (s : Schedule ι H n) (π : Projection ι G)
    {J K : Jet ι} {f g : Lifts ι}

def HasWitness (k : ℕ) (f : Lifts ι) (J : Jet ι) :=
  Represents s.t H.val (s.rad k) (s.bound k) (n+2) J (action f)

lemma pairing_price (k : ℕ) :
    6*s.bound k + 2*s.bound k^logExp ι n ≤ s.bound (k+1) := by
  have e := price_le ι n (s.range k)
  have hr := s.nn k
  have hw : 0 ≤ work ι H.val (s.bound k) (n+2) :=
    (Taylor.Window.mpos (⟨_,_,_,_,s.range k⟩ : Taylor.Window ι n))
  have hk := (basic ι (zero_le_one.trans (nom_one H.property (show 2 ≤ n+2 by omega)))).1
  have hd : 0 ≤ derivative ι n H.val (s.bound k) := by unfold derivative Stage.size;positivity
  have hp := pow_nonneg hr (prodExp ι n)
  have hs := pow_nonneg hr (shortExp ι n)
  rw [s.bound_next]
  unfold price Stage.productPrice at e
  change 0 ≤ s.bound k^(uniform_product ι n).choose at hp
  change 0 ≤ s.bound k^(Stage.short_product ι n).choose at hs
  unfold prodExp at e
  linarith

lemma individual_pair (a : s.HasWitness k f J) (b : s.HasWitness k g K)
    (hu : s.Live k) (he : Near (s.t^(n+2)*s.bound k) (action f) (action g)) :
    Near (s.t^(n+2)*(6*s.bound k)) (total s.t (n+2) J) (total s.t (n+2) K) := by
  have hH := zero_le_one.trans H.property
  have hr := s.nn k
  have ha := a.toEffective.field s.pos s.unit hr H.property (by omega)
  have hb := b.toEffective.field s.pos s.unit hr H.property (by omega)
  have h₀ : 6*loss ι (nominal H.val (n+2))*Stage.size ι n H.val s.t (s.bound k) ≤ 1 := by
    have hh := (basic ι (zero_le_one.trans (nom_one H.property (show 2 ≤ n+2 by omega)))).1
    exact (mul_le_mul_of_nonneg_left (Stage.size_mono ι n H s.pos.le
      (le_add_of_nonneg_right (pow_nonneg hr (shortExp ι n)))) (by positivity)).trans (s.ready hu)
  have hm := (a.close.symm.trans he).trans b.close
  exact (Cube.close_of_omega (nom_one H.property (by omega)) (a.toEffective.cube hH)
    (b.toEffective.cube hH) ha hb h₀ hm).mono (le_of_eq (by ring))

lemma single (hu : s.Live k) (a : s.HasWitness k f J) (hs : commutes s.sym (action f)) :
    s.Principal π (k+1) (π.ρ f) ∧
      Near (s.t^(n+2)*s.bound k^logExp ι n)
        (Stage.field s.t (π.sectionAt H n s.t (π.ρ f))) (total s.t (n+2) J) := by
  let w : Taylor.Window ι n := ⟨_,_,_,_,s.range k⟩
  have hf : SmallLift f := (w.near_id a).mono (s.chart_bound hu)
  have e := ((Taylor.uniform ι n).choose_spec _ _ _ _ (s.range k) (s.logs_small hu)).1
    _ _ (action_smooth f).continuous a
  have hh : s.bound k^logExp ι n ≤ s.bound (k+1) := by
    linarith [s.pairing_price k,s.nn k,pow_nonneg (s.nn k) (logExp ι n)]
  refine ⟨⟨?_,?_,?_,π.section_support H n s.pos s.unit rfl hs,?_⟩,?_⟩
  · rw [π.selected_eq hf rfl]
  · rw [π.selected_eq hf rfl];exact hf
  · rw [π.selected_eq hf rfl];exact hs
  · rw [π.selected_eq hf rfl,π.section_small H n s.t hf rfl,Link,s.rad_next]
    exact Graded.enlarge s.pos.le hh e.1
  · rw [π.section_small H n s.t hf rfl];exact e.2.2

theorem individual (hu : s.Live k) (a : s.HasWitness k f J) (b : s.HasWitness k g K)
    (hf : commutes s.sym (action f)) (hg : commutes s.sym (action g))
    (he : Near (s.t^(n+2)*s.bound k) (action f) (action g)) :
    s.Coherent π (k+1) (π.ρ f) (π.ρ g) := by
  obtain ⟨u,hu'⟩ := s.single π hu a hf
  obtain ⟨v,hv'⟩ := s.single π hu b hg
  refine ⟨u,v,⟨u.linked.fits,v.linked.fits,?_⟩⟩
  have hh := s.individual_pair a b hu he
  apply ((hu'.trans hh).trans hv'.symm).mono
  apply le_trans _ (mul_le_mul_of_nonneg_left (s.pairing_price k) (pow_nonneg s.pos.le _))
  exact le_of_eq (by ring)

theorem initial_set (hu : s.Live k) (S : Set (Lifts ι))
    (a : ∀ f ∈ S, ∃ J, s.HasWitness k f J)
    (b : ∀ f ∈ S, commutes s.sym (action f))
    (c : ∀ f ∈ S, ∀ g ∈ S, Near (s.t^(n+2)*s.bound k) (action f) (action g)) :
    (s.actual π).good (k+1) (π.ρ '' S) := by
  rintro _ ⟨f,hf,rfl⟩ _ ⟨g,hg,rfl⟩
  obtain ⟨J,hJ⟩ := a f hf
  obtain ⟨K,hK⟩ := a g hg
  exact s.coherent_actual π (s.individual π hu hJ hK (b f hf) (b g hg) (c f hf g hg))

end HaefligerThurston.Fourier.Schedule
