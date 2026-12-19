import FourierGaugeExtension
/-!
# The global joint extension for products of two varying periodic maps
-/
noncomputable section
namespace HaefligerThurston.Fourier.Gauge
open Rapid AffinePlot AffinePlot.Sheets Smooth Prefix Prefix.Torus
open scoped Topology ContDiff NNReal Classical

variable {ι X Y : Type} [Fintype ι] {n m k j r K : ℕ}
  {a b c d ε : ℝ} {A B : ℕ → ℝ} {g h f v : Lifts ι}
  {u w : Point m → Lifts ι}

abbrev Total (ι : Type) [Fintype ι] (m : ℕ) := Param m × Space ι

def offset (m : ℕ) (g : Lifts ι) : Total ι m → Space ι :=
  AffinePlot.Sheets.displacement g ∘ ContinuousLinearMap.snd ℝ (Param m) (Space ι)

def vertical (U : Total ι m→Space ι) : Total ι m → Total ι m :=
  (ContinuousLinearMap.inr ℝ (Param m) (Space ι)) ∘ U

lemma offset_smooth (m : ℕ) (g : Lifts ι) : ContDiff ℝ ∞ (offset m g) :=
  (regular g).smooth.comp (ContinuousLinearMap.snd ℝ (Param m) (Space ι)).contDiff

lemma offset_size (m : ℕ) (e : torusGauge g r ≤ a) : Size (offset m g) r a :=
  pre (ContinuousLinearMap.norm_snd_le ..) (regular g).smooth ((Tame.size _ _).mono le_rfl e)

lemma vertical_size {U : Total ι m→Space ι} (h : ContDiff ℝ ∞ U) (e : Size U r a) :
    Size (vertical U) r a :=
  post (ContinuousLinearMap.norm_inr_le_one ..) h e

lemma vertical_smooth {U : Total ι m→Space ι} (h : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (vertical U) :=
  (ContinuousLinearMap.inr ℝ (Param m) (Space ι)).contDiff.comp h

lemma vertical_diff (U V : Total ι m→Space ι) :
    vertical (U+V) - vertical V = vertical U := by
  funext x;rw [vertical,vertical,vertical,Pi.sub_apply,Function.comp_apply,Function.comp_apply,
    Function.comp_apply,Pi.add_apply,map_add,add_sub_cancel_right]

lemma vertical_eq {U : Total ι m→Space ι} {t : Point m} {x : Space ι}
    (e : U (t.val,x) = action g x-x) :
    (vertical U + (id : Total ι m → Total ι m)) (t.val,x) = (t.val,action g x) := by
  change ((0:Param m),U (t.val,x)) + (t.val,x) = _
  rw [Prod.mk_add_mk,zero_add,e,sub_add_cancel]

def Varies (d : ℝ) (B : ℕ→ℝ) (u : Point m→Lifts ι) (g : Lifts ι) :=
  Extension d B (fun t => action (u t)-action g)

lemma combined {U V : Total ι m→Space ι} {t : Point m}
    (hu : ∀ x, U (t.val,x) = (action f-action g) x)
    (hv : ∀ x, V (t.val,x) = (action v-action h) x)
    (x : Space ι) :
    delta (offset m g) U V (vertical (V+offset m h)) (vertical (offset m h)) (t.val,x) =
      (action (f*v)-action (g*h)) x := by
  have a : (V+offset m h) (t.val,x) = action v x-x := by
    change V (t.val,x)+(action h x-x) = _
    rw [hv,Pi.sub_apply,sub_add_sub_cancel]
  have b : offset m h (t.val,x) = action h x-x := rfl
  rw [delta,Pi.add_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,Function.comp_apply,
    Function.comp_apply,vertical_eq a,vertical_eq b,hu,hv]
  change (action v x-action h x)+(action f (action v x)-action g (action v x))+
    (action g (action v x)-action v x-(action g (action h x)-action h x)) =
    action f (action v x)-action g (action h x)
  abel

theorem Varies.mul (x : Varies d B u g) (y : Varies d B w h) (e : d ≤ 1)
    (hb : ∀ r, 0≤B r)
    (hg : ∀ r, torusGauge g r≤A r) (hh : ∀ r, torusGauge h r≤A r) :
    Varies d (fun r => joinCost r (A (r+1)) (B (r+1))) (fun t => u t*w t) (g*h) := by
  obtain ⟨U,hU,bU,vU⟩ := x
  obtain ⟨V,hV,bV,vV⟩ := y
  have q : ContDiff ℝ ∞ (V+offset m h) := hV.add (offset_smooth m h)
  have a := vertical_smooth q
  have b := vertical_smooth (offset_smooth m h)
  refine ⟨_,delta_smooth (offset_smooth m g) hU hV a b,?_,fun t x => combined (vU t) (vV t) x⟩
  intro r
  have c := add hV (offset_smooth m h) (bV (r+1)) (offset_size m (hh _))
  have v := mul_le_of_le_one_left (hb (r+1)) e
  apply delta_size (offset_smooth m g) hU hV a b (offset_size m (hg _))
    (resize (bU _) (Nat.le_succ _) le_rfl) (resize (bV _) (Nat.le_succ _) le_rfl)
  · exact resize (vertical_size q c) le_rfl (by linarith)
  · exact resize (vertical_size (offset_smooth m h) (offset_size m (hh _))) le_rfl
      (le_add_of_nonneg_right (hb _))
  · rw [vertical_diff]
    exact resize (vertical_size hV (bV _)) (Nat.le_succ _) le_rfl

end HaefligerThurston.Fourier.Gauge
