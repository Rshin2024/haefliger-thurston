import FourierAmplify
/-!
# Order-r accuracy on the original witnesses at high input precision

The normalized formal labels and their size bounds stay unchanged.
In order one the extra assumption on the raw maps is double precision
and a second-order bound. No derivatives of a raw comparison error are
taken in constructing the auxiliary witness.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Upgrade
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n m k j r : ℕ}
    {G : Type} [Monoid G] {s : Schedule ι H n} {d : Schedule ι H m}
    {π : Projection ι G} {g : G} {raw : Set G} {A B C τ : ℝ}
    {f h : Lifts ι}

def tail (d : Schedule ι H m) (j : ℕ) :=
  d.bound j + d.bound j ^ (uniform_tail ι m).choose

lemma tail_nn (d : Schedule ι H m) (j : ℕ) : 0 ≤ tail d j :=
  add_nonneg (d.nn j) (pow_nonneg (d.nn j) _)

lemma approximate {x : F ι H m} (h : d.Link j x f) :
    ∃ U, Cube (nominal H.val (m+2)) U ∧
      Near (d.t^(m+2)*tail d j) (AffinePlot.Sheets.displacement f) U :=
  (uniform_tail ι m).choose_spec _ _ _ _ (d.range j) x.jet (action f) h

lemma approximate_sub {x y : F ι H m} (hf : d.Link j x f) (hh : d.Link j y h) :
    ∃ U, Cube (nominal H.val (m+2)) U ∧ Near (d.t^(m+2)*(2*tail d j))
      (AffinePlot.Sheets.displacement f - AffinePlot.Sheets.displacement h) U := by
  obtain ⟨U,hU,a⟩ := approximate hf;obtain ⟨V,hV,b⟩ := approximate hh
  refine ⟨U-V,hU.sub hV,fun z => ?_⟩
  rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm]
  exact ((norm_sub_le _ _).trans (add_le_add (a z) (b z))).trans_eq (by ring)

lemma compare {x y : F ι H m} (hf : d.Link j x f) (hh : d.Link j y h)
    (ht : 0<τ) (hu : τ≤1) (hd : d.t^(m+2)=τ^(r+1))
    (a : torusGauge f (r+1) ≤ A) (b : torusGauge h (r+1) ≤ B)
    (c : Near (τ*C) (action f) (action h)) :
    Rapid.Size (action f-action h) r
      (τ*price ι r (nominal H.val (m+2)) (A+B) C (2*tail d j)) := by
  obtain ⟨U,hU,e⟩ := approximate_sub hf hh
  rw [hd] at e
  have he : action f-action h =
      AffinePlot.Sheets.displacement f - AffinePlot.Sheets.displacement h := by
    rw [AffinePlot.Sheets.displacement,AffinePlot.Sheets.displacement,sub_sub_sub_cancel_right]
  have hc : Small (τ*C) (AffinePlot.Sheets.displacement f - AffinePlot.Sheets.displacement h) :=
    he ▸ c.small
  rw [he]
  exact sharpen ht hu (nom_one H.property (by omega))
    (mul_nonneg (by norm_num) (tail_nn _ _)) (sub_regular (regular f) (regular h))
    (sub_size (regular f) (regular h) ((Tame.size f _).mono le_rfl a)
      ((Tame.size h _).mono le_rfl b)) hc hU e

def budget (s : Schedule ι H n) (k r : ℕ) (d : Schedule ι H m) (A B : ℝ) :=
  price ι r (nominal H.val (m+2)) (s.wordBound k r A B+s.flowBound (k+1) (r+1))
    (s.bound (k+1)) (2*tail d (2^k))

theorem accurate [Nonempty ι] (e : s.Live (k+1)) (hd : Compatible s k d)
    (q : m+2=(n+2)*(r+1)) (hb : 0≤B) (hi : InputBound π raw (r+1) A B)
    (ha : ∀ f ∈ raw, Traced d π 0 f) (p : s.Principal π (k+1) g) (w : s.Word π raw k g) :
    Rapid.Size (action (π.selected g) - omega (Stage.field s.t (π.sectionAt H n s.t g))) r
      (s.t^(n+2) * budget s k r d A B) := by
  obtain ⟨x,hx⟩ := (hd.word ha w).chosen hd.live
  have h : Stage.Bound (n+2) s.t (s.rad (k+1)) (s.bound (k+1))
      (π.sectionAt H n s.t g) := p.linked.fits
  have hy := d.link_mono (Nat.zero_le (2^k)) (hd.flow_link le_rfl h)
  have h₁ := s.word_gauge π (s.live_mono (Nat.le_succ _) e) hb hi w p
  have h₂ := s.generated_high e h (r+1)
  have hc : Near (s.t^(n+2)*s.bound (k+1)) (action (π.selected g))
      (action (flow s.t (π.sectionAt H n s.t g))) := by
    rw [action_flow];exact p.linked.close
  have hq : d.t^(m+2)=(s.t^(n+2))^(r+1) := by rw [hd.time,q,pow_mul]
  rw [←action_flow,budget]
  exact compare (τ:=s.t^(n+2)) (C:=s.bound (k+1)) hx hy (pow_pos s.pos _)
    (pow_le_one₀ s.pos.le s.unit) hq h₁ h₂ hc

end HaefligerThurston.Fourier.Upgrade
