import FourierUpgradeCost
/-!
# Single-clock spatial accuracy for the signed Wall transfer

The original nominal resolution remains at time precision N. One
auxiliary estimate on the raw displacements pays for order r of
actual errors. The two transfer widths and actual word lengths are
unchanged. The case r=1 uses only accuracy 2N on the raw tails.
-/
noncomputable section
namespace HaefligerThurston.Fourier
open Smooth Prefix.Graded Prefix.Torus AffinePlot.Sheets
open Wall Wall.Tuples Wall.Pool Wall.Tuples.Cluster
open HaefligerThurston.Refinement.Tuples

def precisionCost (ι : Type) [Fintype ι] [DecidableEq ι] (n q k r j p : ℕ) :=
  max (Upgrade.power ι n (k+rowCost r p+3) q) (Upgrade.power ι n (k+fillCost r j p) q)

namespace Schedule
variable {ι I : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n : ℕ}
    {G : Type} [Monoid G] (s : Schedule ι H n) (π : Projection ι G) (raw : Set G)
    {h : I → ℕ} {k j m r p l M q : ℕ}
    {B : Labels h p} {Y : Matrix (shape (F ι H n)) h} {u : Y.Filler}

def Accuracy (k q : ℕ) (g : G) :=
  Rapid.Size (action (π.selected g)-omega (Stage.field s.t (π.sectionAt H n s.t g))) q
    (s.t^(n+2) * s.R^Upgrade.power ι n k q)

def Spatial (B : Labels h p) (k l q : ℕ) (z : I →₀ Normal G) :=
  z ∈ graded (shape G) h l ∧
  ∃ (i : I) (w : List G), B.ok k i ∧ w.length ≤ 2^k+1 ∧ 0 < w.length ∧
    (∀ g ∈ w, s.Word π raw k g ∧ s.High π raw k g ∧ s.Accuracy π k q g) ∧
    (∀ g ∈ w, ∀ j ∈ w, s.Coherent π (k+1) g j) ∧ z = Finsupp.single i (simplex w)

variable [Nonempty ι]
lemma spatial (e : s.t*s.R^Upgrade.power ι n k q ≤ 1) (a : Upgrade.Raw s π raw q)
    {z : I →₀ Normal G} (v : s.Controlled π raw B k l z) :
    s.Spatial π raw B k l q z := by
  obtain ⟨u,i,w,hb,hw,hp,hg,hj,hz⟩ := v
  refine ⟨u,i,w,hb,hw,hp,?_,hj,hz⟩
  intro g h
  exact ⟨(hg g h).1,(hg g h).2,Upgrade.accuracy e a (hj g h g h).left (hg g h).1⟩

theorem spatial_transfer
    (d : (s.formal.pool (poly M)).rows B Y.row r)
    (f : (s.formal.pool (poly M)).fast B Y u j)
    (e : l < p) {z : I →₀ Normal G} (g : Terms (s.RawItem π raw B k l) m z)
    (a : Upgrade.Raw s π raw q) (clock : s.t*s.R^precisionCost ι n q k r j p ≤ 1) :
    Terms (s.Spatial π raw B (k+rowCost r p+3) (l-1) q)
      (m * allowance M (k+rowCost r p+3)) ((transfer (π.evaluate s.t) Y).d z) ∧
    Terms (s.Spatial π raw B (k+fillCost r j p) (l+1) q)
      (m * allowance M (k+fillCost r j p))
      ((transfer_fill (π.evaluate s.t) Y (π.sectionAt H n s.t) u).value l z) := by
  unfold precisionCost at clock
  have h₁ := Upgrade.relax (s:=s) (le_max_left _ _) clock
  have h₂ := Upgrade.relax (s:=s) (le_max_right _ _) clock
  have h : s.Live (max (k+rowCost r p+3) (k+fillCost r j p)+1) := by
    rcases le_total (k+rowCost r p+3) (k+fillCost r j p) with h|h
    · rw [max_eq_right h];exact Upgrade.affordable h₂
    · rw [max_eq_left h];exact Upgrade.affordable h₁
  obtain ⟨v,w⟩ := s.high_transfer π raw d f e g h
  exact ⟨v.relax (fun _ => s.spatial π raw h₁ a),w.relax (fun _ => s.spatial π raw h₂ a)⟩

end Schedule
end HaefligerThurston.Fourier
