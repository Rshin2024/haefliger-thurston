import FourierGraphDestinations
/-!
# Jointly bounded products and normalization of small plots
-/
noncomputable section
namespace HaefligerThurston.Fourier.Graph
open Smooth AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff

variable {ι : Type} [Fintype ι]

open AffinePlot Rapid
variable {X Y : Type} {n m k j r : ℕ} {d c ε : ℝ} {A B C : ℕ→ℝ}
  {p : Point n→Actual ι} {g : Point n→Lifts ι}
  {γ : Point m→Ω ι→Point n}

variable {h : Point n→Lifts ι}

def mulCost (A B : ℕ→ℝ) (r : ℕ) :=
  Gauge.price r (A r) (B (r+1)+1)+B r

lemma mul_nn (ha : ∀ r, 0≤A r) (hb : ∀ r, 0≤B r) (r : ℕ) :
    0≤mulCost A B r :=
  add_nonneg (Gauge.price_nn (ha _) (add_nonneg (hb _) zero_le_one) _) (hb _)

lemma Controlled.const (v : Controlled d A g) (t : Point n) (m : ℕ) :
    Controlled d A (fun _ : Point m => g t) :=
  Gauge.Extension.const (regular _).smooth (fun r => (Tame.size _ _).mono le_rfl (v.slice t r))

theorem Controlled.mul (v : Controlled d A g) (w : Controlled d B h)
    (hb : ∀ r, 0≤B r) (hu : d≤1) :
    Controlled d (mulCost A B) (fun t => g t * h t) := by
  obtain ⟨F,hF,sF,eF⟩ := v
  obtain ⟨V,hV,sV,eV⟩ := w
  have hs := Gauge.vertical_smooth hV
  let Y := Gauge.vertical V + (id : ambient n ι → ambient n ι)
  have hy : ContDiff ℝ ∞ Y := hs.add contDiff_id
  refine ⟨F ∘ Y + V,(hF.comp hy).add hV,?_,?_⟩
  · intro r
    have hr := Gauge.shift_bound hs (Gauge.vertical_size hV (sV (r+1)))
    have hm : Size (fderiv ℝ Y) r (B (r+1)+1) := Gauge.resize hr le_rfl
      (add_le_add (mul_le_of_le_one_left (hb _) hu) le_rfl)
    have a := Gauge.compose hF hy (le_add_of_nonneg_left (hb _)) (sF r) hm
    exact Gauge.resize (Gauge.add (hF.comp hy) hV a (sV r)) le_rfl
      (le_of_eq (by unfold mulCost Gauge.price;ring))
  · intro t x
    have y : Y (t.val,x)=(t.val,action (h t) x) :=
      Gauge.vertical_eq (g:=h t) (eV t x)
    rw [Pi.add_apply,Function.comp_apply,y,eF,eV]
    change (action (g t) (action (h t) x)-action (h t) x) +
      (action (h t) x-x) = action (g t) (action (h t) x)-x
    exact sub_add_sub_cancel ..

def normalize (g : Point n→Lifts ι) := fun t => g t * (g (corner 0))⁻¹
def normalizeAt (p : Point n→Actual ι) := fun t => p t * (p (corner 0))⁻¹

lemma Controlled.normalize (v : Controlled d A g) (w : Controlled d B (fun t => (g t)⁻¹))
    (hb : ∀ r, 0≤B r) (hu : d≤1) :
    Controlled d (mulCost A B) (Graph.normalize g) :=
  v.mul (w.const (corner 0) _) hb hu

lemma normalize_projects (h : ∀ t, (torus ι).ρ (g t)=p t) :
    ∀ t, (torus ι).ρ (normalize g t) = normalizeAt p t := by
  intro t
  rw [normalize,normalizeAt,map_mul,map_inv,h,h]

end HaefligerThurston.Fourier.Graph
