import FourierRoundLiteral
/-!
# Interpreting paired output as actual motion and normalized next-cycle data
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Round
open Finsupp hiding some
open Wall Wall.Tuples Wall.Tuples.Bridge
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall.Tuples.Tensor Wall.Tuples.Relative
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets

variable {ι I J : Type} [Fintype ι] {D C k n m p r v ν L : ℕ}
  {s i : I} {j : J} {h : I → ℕ} {l : J → ℕ}
  {x : Col I (Actual ι)} {w : Col (I × J) (Actual ι)} {a b : Actual ι}
  {S : Scale.Tags I} {V : Scale.Tags J} {F : Set I} {P : Wall.Price}
  {X : Matrix (shape (Actual ι)) h} {Y : Matrix (shape (Actual ι)) l}
  {Z : ℕ → Set (Lifts ι)} {U : Set (Lifts ι)} {δ : ℝ}
  {g : Age.Grades h ν}

open Wall.Tuples.Paired Real
variable {d q M : ℕ} {f o : Bool} {t : Bootstrap.Parameters} {T : Bootstrap.Tower t}

structure Packet (T : Bootstrap.Tower t) (m : ℕ) (F : Set I) (h : I→ℕ)
    (d q : ℕ) (f : Bool) (M : ℕ) (x : Col I (Actual ι)) : Prop where
  shape : Terms (Plain F h d q) M x
  bounds : Age.Bounds T m f x
  low : ∀ g∈Age.entries x, torusGauge g 1 ≤ Age.size T m f

lemma Packet.grade (u : Packet T m F h d q f M x) :
    x ∈ graded (Wall.Tuples.shape (Actual ι)) h q ∧ x ∈ Wall.low (Normal (Actual ι)) h d :=
  ⟨u.shape.mem _ (fun _ t => Literal.deg t),u.shape.mem _ (fun _ t => Literal.low t)⟩

lemma Packet.support (u : Packet T m F h d q f M x) :
    ↑(Round.support x) ⊆ F ∧ (Round.support x).card≤M := literal_tags u.shape

lemma Packet.trim (u : Packet T m F h d q f M x) {A : Set I}
    (h₀ : ↑(Round.support x) ⊆ A) : Packet T m A h d q f M x :=
  ⟨restrict_terms u.shape h₀,u.bounds,u.low⟩

lemma Packet.width (u : Packet T m F h d q f M x) (e : M≤r) :
    Packet T m F h d q f r x := ⟨u.shape.enlarge e,u.bounds,u.low⟩

lemma Packet.high (u : Packet T m F h d q f M x) :
    ∀ g∈Age.entries x ∪ Age.ratios x, ∀ r, t.r₀ ≤ r → torusGauge g r ≤ T.upper m r :=
  fun g a => a.elim (u.bounds.actors g) (u.bounds.high g)

variable [DecidableEq ι] {z : Mix.Profile} {ok : T.Ready m} {θ : ℝ} {e : t.ε≤θ}
    {v₀ : Mix.Permit (schedule n ok e ∅) U z P D p}

theorem interpret (u : Mix.Output ok e (Mix.carry t) v₀)
    (w : Terms (Literal F h d q (v₀.guard.scale.near k f)) M x)
    (hd : k≤D) : Packet T m F h d q f M x := by
  have at_pin (t) (ht : t∈(pack x).support) := term_at (literal_pure _ _ _ _ _) w ht
  have low (a b) (hv : v₀.guard.scale.near k f a b) :
      torusGauge (Mix.quotient a b) 1 ≤ Age.size T m f := by
    cases f
    · exact u.coarse_edge hd hv
    · exact u.fine_edge hd hv
  refine ⟨w.relax (fun _ g => g.plain),⟨?_,?_,?_,?_⟩,?_⟩
  · intro t ht a ha
    exact (u.signed hd ((at_pin t ht).center ha)).1
  · rintro _ ⟨t,ht,a,ha,rfl⟩ r hr
    exact (u.high hd ((at_pin t ht).center ha) r hr).2
  · rintro _ ⟨t,ht,a,ha,b,hb,rfl⟩
    exact low _ _ ((at_pin t ht).edge ha hb)
  · rintro _ ⟨t,ht,a,ha,b,hb,rfl⟩ r hr
    exact (u.high hd ((at_pin t ht).edge ha hb) r hr).1
  · rintro _ ⟨t,ht,a,ha,rfl⟩
    rw [←Mix.quotient_one]
    exact low _ _ ((at_pin t ht).center ha)

theorem normalize (u : Mix.Output ok e (Mix.carry t) v₀)
    (w : Terms (v₀.guard.scale.slot S h (fun _ => f) k o q) M x)
    (he : x ∈ Wall.low (Normal (Actual ι)) h d) (hq : d≤q) (hd : k+2≤D)
    (ha : ∀ i, h i < d → S.ok k i → i∈F) :
    Packet T m F h d q f M (normalizer I (Actual ι) x) :=
  interpret u (normalize_terms w he hq ha) hd

end HaefligerThurston.Fourier.Tower.Round
