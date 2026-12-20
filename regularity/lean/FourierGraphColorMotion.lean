import FourierGraphColorPrice
/-!
# Seam and action identities for the same certified rows as the cut construction
-/
noncomputable section
namespace HaefligerThurston.Fourier.Graph
open HaefligerThurston.Smooth AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff

variable {ι : Type} [Fintype ι]

open AffinePlot Rapid
variable {X Y : Type} {n m k j r : ℕ} {d c ε : ℝ} {A B C : ℕ→ℝ}
  {p : Point n→Actual ι} {g : Point n→Lifts ι}
  {γ : Point m→Ω ι→Point n}

namespace Color
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Diagram.Grid
open scoped Diagram Classical
variable {κ κ' : Type} {E V W : Set (Ω ι)}

variable {z : Cycle ι κ} {F H : Palette ι κ (Fin (n+1))}

open Localize
variable {N b a : ℕ} {D : Localize.Gate ι N b} {U L H' K : Markers ι N}
    {q : Gauge.Tag ι} {S : Set (Space ι)} {R : Gauge.Rates}

variable {σ η : Localize.Label ι N}


variable {w : (ι→ℤ)→κ} {M : Model ι (Fin (m+1))}

def Fits (D : Localize.Gate ι N b) (j k : ℕ) (σ : Localize.Label ι N)
    (F : Palette ι κ (Fin (n+1))) :=
  Good (protect σ.walls (tolerance N b) k) (D.bound j k) (D.high k) F

abbrev Painted (D : Localize.Gate ι N b) (j k : ℕ) (σ : Localize.Label ι N)
    (w : (ι→ℤ)→κ) (F : Palette ι κ (Fin (n+1))) :=
  Wrapped (first σ) w (D.bound j k)
    (Sheet.charge (first σ) (half_pos N) (half_small N) (D.high k)) F

lemma Fits.drop (f : Fits D j k σ F) (v : σ.Edge η) : Fits D j k η F :=
  Good.weaken f (protect_mono (tolerance_pos ..).le v.included le_rfl)
    (D.pos _) le_rfl le_rfl (Localize.positive ι D.rates N k)

lemma Fits.pull (f : Fits D j k σ F) (e : k<b) (r : m≤N+2)
    (u : Fin (m+1)→Fin (n+1)) : Fits D j (k+1) σ (F.pull u) :=
  (Good.pull (enough (D.ok _ e.le)) u f).weaken
    (protect_mono (tolerance_pos ..).le Set.Subset.rfl (Nat.le_succ _))
    (D.pos _) (D.wider (Nat.le_succ _) (by omega)) (Localize.faces r)
    (Localize.positive ι D.rates N _)

lemma mover (a : Localize.Moves (tolerance N b) D.rates S (D.scale j) M) (k : ℕ) :
    Actor S D.rates (D.bound j k) (tolerance N b) M := by
  constructor
  intro r f
  obtain ⟨g,h,u⟩ := a r f
  exact ⟨g,Localize.enlarge h (D.anti (Nat.sub_le _ _)),u⟩

lemma Fits.join [DecidableEq ι] (f : Fits D j k σ F) (e : k<b) (p : r≤N+2)
    (v : Localize.Moves (tolerance N b) D.rates S (D.scale j) M)
    (u : Fin (r+1)→(Fin (m+1)×Fin (n+1))) :
    Fits D j (k+1) σ ((Color.join M F).pull u) :=
  (Good.join (enough (D.ok _ e.le)) (allows (spend Set.Subset.rfl)) (mover v _) f u).weaken
    Set.Subset.rfl (D.pos _) (D.wider (Nat.le_succ _) (by omega)) (Localize.acts p)
    (Localize.positive ι D.rates N _)

theorem Safe.face (s : Safe D) (p : σ.Protected Set.univ) (e : k≤b)
    (f : Fits D j k σ F) (u : Fin (m+1)→Fin (n+1))
    (x : Painted D j k σ w F) (y : Painted D j (k+1) σ w (F.pull u))
    (t : Point m) (z : Space ι) :
    y.perm t (x.perm (bary (corner ∘ u) (corner 0)) z) =
      x.perm (bary (corner ∘ u) t) z :=
  Wrapped.face x u y f (covers p e) ((s.small _ e).trans
    ((small_band N).trans (by norm_num))) (s.small _ e) _ _

theorem Safe.act (s : Safe D) (p : σ.Protected Set.univ) (e : k<b) (a : r≤N+2)
    (f : Fits D j k σ F)
    (v : Localize.Moves (tolerance N b) D.rates S (D.scale j) M)
    (u : Fin (r+1)→(Fin (m+1)×Fin (n+1)))
    (x : Painted D j k σ w F) (y : Painted D j (k+1) σ w ((Color.join M F).pull u)) :
    ∃ h : Point r→Lifts ι,
      Gauge.Realizes (Localize.actual M) (Prod.fst ∘ u) S D.rates (D.bound j k) h ∧
      (∀ t, torusGauge (h t) 1 ≤ tolerance N b) ∧
      ∀ (t : Point r) (z : Space ι),
      y.perm t (action (h (corner 0)) (x.perm (bary (corner ∘ (Prod.snd ∘ u)) (corner 0)) z)) =
        action (h t) (x.perm (bary (corner ∘ (Prod.snd ∘ u)) t) z) :=
  Wrapped.act x u y (mover v k) f (covers p e.le) (enough (D.ok _ e.le))
    ((s.small _ e.le).trans ((small_band _).trans (by norm_num)))
    (s.small _ e.le) (thin ..) ((s.pulled _ e a).trans (half_small _))
    (by linarith [thin N b,s.pulled j e a,small_band N])

end Color

end HaefligerThurston.Fourier.Graph
