import FiniteDirect.LocalExtension
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Passing between uniform local identities and germs on sequences. -/
noncomputable section
open Filter
open scoped commutatorElement
namespace FiniteOrderTools.Local
open FiniteOrderTools.Summation

abbrev Tail (G : Type) := Germ (atTop : Filter ℕ) G
def tail {G : Type} (x : ℕ → G) : Tail G := ↑x

theorem tail_eq {G : Type} {x y : ℕ → G} :
    tail x = tail y ↔ ∀ᶠ i in atTop, x i = y i := Germ.coe_eq

theorem representative {G : Type} (x : Tail G) : ∃ u : ℕ → G, tail u = x :=
  Germ.inductionOn x fun u => ⟨u,rfl⟩

/-- For the intended instance b controls compact support, m controls
the derivative range and accuracy, and K is the subgroup of rapid tails. -/
structure Scale (G : Type) [Group G] where
  K : Subgroup (Tail G)
  U : ℕ → ℕ → Set G
  enlarge : ∀ b b' m, b ≤ b' → U b m ⊆ U b' m
  diagonal : ∀ b (u : ℕ → G), (∀ m, u m ∈ U b m) → tail u ∈ K
  rapid : ∀ u : ℕ → G, tail u ∈ K → ∃ b, ∀ m, ∀ᶠ i in atTop, u i ∈ U b m

namespace Scale
variable {G A : Type} [Group G] [AddCommGroup A] (D : Scale G)

/-- A property on small tuples in each support bound holds eventually
on each triple of rapid sequences. -/
lemma three {P : G → G → G → Prop}
    (h : ∀ b, ∃ m, ∀ x ∈ D.U b m, ∀ y ∈ D.U b m, ∀ z ∈ D.U b m, P x y z)
    (x y z : ℕ → G) (hx : tail x ∈ D.K) (hy : tail y ∈ D.K) (hz : tail z ∈ D.K) :
    ∀ᶠ i in atTop, P (x i) (y i) (z i) := by
  obtain ⟨a,ha⟩ := D.rapid x hx
  obtain ⟨b,hb⟩ := D.rapid y hy
  obtain ⟨c,hc⟩ := D.rapid z hz
  obtain ⟨m,hm⟩ := h (a+b+c)
  filter_upwards [ha m,hb m,hc m] with i hi hj hk
  exact hm _ (D.enlarge a _ _ (by omega) hi) _ (D.enlarge b _ _ (by omega) hj)
    _ (D.enlarge c _ _ (by omega) hk)

lemma two {P : G → G → Prop}
    (h : ∀ b, ∃ m, ∀ x ∈ D.U b m, ∀ y ∈ D.U b m, P x y)
    (x y : ℕ → G) (hx : tail x ∈ D.K) (hy : tail y ∈ D.K) :
    ∀ᶠ i in atTop, P (x i) (y i) := by
  apply D.three (P := fun a b _ => P a b) _ x y y hx hy hy
  intro b
  obtain ⟨m,hm⟩ := h b
  exact ⟨m,fun _ h1 _ h2 _ _ => hm _ h1 _ h2⟩

lemma uniform {P : G → G → Prop}
    (h : ∀ x y : ℕ → G, tail x ∈ D.K → tail y ∈ D.K → ∀ᶠ i in atTop, P (x i) (y i))
    (b : ℕ) : ∃ m, ∀ x ∈ D.U b m, ∀ y ∈ D.U b m, P x y := by
  by_contra! hn
  choose x hx y hy bad using hn
  obtain ⟨i,hi⟩ := (h x y (D.diagonal b x hx) (D.diagonal b y hy)).exists
  exact bad i hi

lemma out (x : D.K) : ∃ u : ℕ → G, ∃ h : tail u ∈ D.K, x = ⟨tail u,h⟩ := by
  obtain ⟨u,he⟩ := representative x.val
  exact ⟨u,he.symm ▸ x.property, Subtype.ext he.symm⟩

/-- Only small arguments in a common compact support enter the law.
The values of c away from the affine chart are arbitrary apart from
the normalized values with an identity argument. -/
structure Chart (c : G → G → A) : Prop where
  left : ∀ x, c 1 x = 0
  right : ∀ x, c x 1 = 0
  assoc : ∀ b, ∃ m, ∀ x ∈ D.U b m, ∀ y ∈ D.U b m, ∀ z ∈ D.U b m,
    c x y + c (x*y) z = c y z + c x (y*z)

variable {D} {c : G → G → A}

def Chart.extensionLaw (h : D.Chart c) : Cocycle D.K (Tail A) where
  c x y := Germ.map₂ c x.val y.val
  left x := by
    obtain ⟨u,_,rfl⟩ := D.out x
    change tail (fun i => c 1 (u i)) = tail (fun _ => 0)
    exact tail_eq.mpr (Eventually.of_forall (fun _ => h.left _))
  right x := by
    obtain ⟨u,_,rfl⟩ := D.out x
    change tail (fun i => c (u i) 1) = tail (fun _ => 0)
    exact tail_eq.mpr (Eventually.of_forall (fun _ => h.right _))
  law x y z := by
    obtain ⟨u,hu,rfl⟩ := D.out x
    obtain ⟨v,hv,rfl⟩ := D.out y
    obtain ⟨w,hw,rfl⟩ := D.out z
    change tail (fun i => c (u i) (v i) + c (u i * v i) (w i)) =
      tail (fun i => c (v i) (w i) + c (u i) (v i * w i))
    exact tail_eq.mpr (D.three h.assoc _ _ _ hu hv hw)

structure Prism (c : G → G → A) (T : MulAut D.K) where
  raw : G → G
  d : G → A
  acts : ∀ x : D.K, (T x).val = Germ.map raw x.val
  law : ∀ b, ∃ m, ∀ x ∈ D.U b m, ∀ y ∈ D.U b m,
      c (raw x) (raw y) - c x y = d (x*y) - d x - d y

lemma Prism.lifts (h : D.Chart c) {T : MulAut D.K} (P : Prism c T) :
    ∃ l, h.extensionLaw.IsLift T l := by
  refine ⟨fun u => Germ.map P.d u.val,?_⟩
  intro x y
  obtain ⟨u,hu,rfl⟩ := D.out x
  obtain ⟨v,hv,rfl⟩ := D.out y
  simp only [Chart.extensionLaw,P.acts]
  change tail (fun i => c (P.raw (u i)) (P.raw (v i)) - c (u i) (v i)) =
    tail (fun i => P.d (u i * v i) - P.d (u i) - P.d (v i))
  exact tail_eq.mpr (D.two P.law _ _ hu hv)
end Scale
end FiniteOrderTools.Local
