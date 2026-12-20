import FourierPassCloud
/-!
# Applying the single-pass estimates at each chosen time
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Pass
open Smooth Prefix Prefix.Phase Prefix.Torus AffinePlot.Sheets Real Filter
open scoped ContDiff Topology

variable {ι : Type} [Fintype ι] {q p n i j k l s m P Q L d r r₀ : ℕ}
  {b : Phase.Frame ι} {T t H A B C ε δ : ℝ} {g h : Lifts ι}
  {f : Torus.Field ι} {M K : ℕ→ℝ}

open Prelim IntegralBar

lemma relax {G : Type} [Group G] {D : IntegralBar.Tower}
    {L : D.Filled q} {f : Prelim.Read D G (n+1)} {g : Prelim.Read D G n}
    {U U' V : Set G} {Z Y Y' : Set (G × G)}
    (v : Prelim.Tests L f g U V Z Y) (a : U'⊆U) (e : Y⊆Y') :
    Prelim.Tests L f g U' V Z Y' where
  scope x h := v.scope x (fun i => a (h i))
  start x h := fun _ u _ t => e (v.start x (fun i => a (h i)) _ u _ t)
  product x h y hy j := fun _ u _ t => e (v.product x (fun i => a (h i)) y hy j _ u _ t)
  earlier x h s y hy := fun _ u _ t => e (v.earlier x (fun i => a (h i)) s y hy _ u _ t)
  pair x y h z hz := fun _ u _ t => e (v.pair x y h z hz _ u _ t)

variable [DecidableEq ι] {S : TorusJets.Schedule b q} {d : Demand}


namespace Route
variable {u : Route S P}

def Works (u : Route S P) (t : ℝ) (r₀ : ℕ) (M : ℕ→ℝ) (s : ℕ)
    (read : ∀ j, Prelim.Read (u.deck.tower s) (Actual ι) j) :=
  ∀ n, s+(n+1)=q →
    Prelim.Tests (u.deck.lists s) (read (n+1)) (read n)
      (u.inputs t r₀ M (s+1)) (u.mid t r₀ M s) (u.prep t r₀ M s) (u.near t r₀ M s)

theorem readers (h : u.Clock t) (hm : ∀ r, 1≤M r) (hr : u.ceiling ≤ r₀) (s : ℕ) :
    ∃ read, u.Works t r₀ M s read := by
  by_cases e : s<q
  · have hu := Row.simple h.small
    let p := (u.prices (s+1)).push ι
    have ht : t^amp S s ≤ t := pow_le_of_le_one h.pos.le hu (by unfold amp;omega)
    have h₀ : (u.part s).rmin ≤ r₀ :=
      (show (u.part s).rmin ≤ (u.part s).limit from le_max_left _ _).trans
        ((u.tall e).trans hr)
    obtain ⟨f,v⟩ := (u.part s).valid _ (pow_pos h.pos _) (ht.trans hu)
      (ht.trans (h.budget _ e).time) _ h₀ _ (p.ge h.pos hu hm)
    refine ⟨f,?_⟩
    intro n hn
    have h₁ : n=depth q s := by unfold depth;omega
    subst n
    apply relax _ (inputs_inside h hm) (mid_pair h hm e)
    dsimp only [inside,mid,prep,entry,Part.error,Part.middlePrice]
    rw [Part.effect_val,pow_mul,pow_mul]
    exact v
  · exact ⟨fun _ _ _ => 1,fun _ he => False.elim (by omega)⟩

end Route

end HaefligerThurston.Fourier.Tower.Pass
