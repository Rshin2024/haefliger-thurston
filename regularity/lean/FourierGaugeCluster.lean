import FourierGaugeActors
/-!
# Multiplication of vertex pairs and an active-depth cluster
-/
noncomputable section
namespace HaefligerThurston.Fourier.Gauge
open Rapid AffinePlot AffinePlot.Sheets Smooth Prefix Prefix.Torus
open scoped Topology ContDiff NNReal Classical

variable {ι X Y : Type} [Fintype ι] {n m k j r K : ℕ}
  {a b c d ε : ℝ} {A B : ℕ → ℝ} {g h f v : Lifts ι}
  {S : Set (Space ι)} {R T : Rates} {γ : Setup ι} {p q u v' : Actual ι}

open Tower
open Wall.Tuples

lemma Pair.disp (x : Pair S R d p q) (r : ℕ) :
    Size (AffinePlot.Sheets.displacement (Mix.pick p) -
      AffinePlot.Sheets.displacement (Mix.pick q)) r (d*R.pair r) := by
  rw [AffinePlot.Sheets.displacement,AffinePlot.Sheets.displacement,sub_sub_sub_cancel_right]
  exact x.diff r

lemma Pair.mul (x : Pair S R d p q) (y : Pair S R d u v')
    (e : R.grow.small ≤ 1/8) (hd : 0≤d) : Pair S R.grow d (p*u) (q*v') := by
  have ht := R.up.low.trans e
  have a := pick_mul x y e
  have b := pick_mul x.symm y.symm e
  constructor
  · rw [a];exact x.left.mul y.left ht
  · rw [b];exact x.right.mul y.right ht
  · rw [a,b,map_mul,map_mul,x.projects.1,x.projects.2,y.projects.1,y.projects.2]
    exact ⟨rfl,rfl⟩
  · intro r
    rw [a,b,action_mul,action_mul]
    have h := product_size (regular (Mix.pick q)).smooth (regular (Mix.pick p)).smooth
      (regular (Mix.pick u)).smooth (regular (Mix.pick v')).smooth
      ((Tame.size _ _).mono le_rfl (x.right.high (r+1)))
      ((Tame.size _ _).mono le_rfl (y.left.high (r+1)))
      ((Tame.size _ _).mono le_rfl (y.right.high (r+1)))
      (x.disp r) (y.disp r) (R.pa r)
    simp only [AffinePlot.Sheets.displacement,sub_add_cancel] at h
    exact resize h le_rfl (mul_le_mul_of_nonneg_left (le_max_right _ _) hd)

namespace Setup

def cloud (γ : Setup ι) (k : ℕ) (U : Set (Actual ι)) :=
  ∀ a∈U, ∀ b∈U, Pair γ.sym (γ.rates k) γ.scale a b

def cluster (γ : Setup ι) : Cluster (Actual ι) where
  good k U := k≤γ.cutoff → γ.cloud k U
  unit k := by
    refine ⟨{1},?_,Set.mem_singleton _⟩
    rintro _ a ha b hb
    rw [Set.mem_singleton_iff.mp ha,Set.mem_singleton_iff.mp hb]
    exact Pair.one _ _ γ.nonneg
  weaken e u h a ha b hb := (u (e.trans h) a ha b hb).up (γ.initial.mono e) γ.nonneg
  mult x y := by
    rename_i k U V
    refine ⟨{g | ∃ a∈U, ∃ b∈V, a*b=g},?_,fun _ ha _ hb => ⟨_,ha,_,hb,rfl⟩⟩
    rintro h _ ⟨a,ha,b,hb,rfl⟩ _ ⟨c,hc,d,hd,rfl⟩
    exact (x (by omega) a ha c hc).mul (y (by omega) b hb d hd) (γ.live h) γ.nonneg

lemma subset {U V : Set (Actual ι)} (u : γ.cloud k U) (e : V ⊆ U) : γ.cloud k V :=
  fun _ a _ b => u _ (e a) _ (e b)

lemma cluster_pair {U : Set (Actual ι)} (u : γ.cluster.good k U) (e : k≤γ.cutoff)
    (ha : p∈U) (hb : q∈U) : Pair γ.sym (γ.rates k) γ.scale p q :=
  u e _ ha _ hb

end Setup

end HaefligerThurston.Fourier.Gauge
