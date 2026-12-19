import FourierSlotTube
import SlitPairs
/-!
# Whole-strip and compact agreement in the actual finite-slot and smooth-tail models
-/
noncomputable section
namespace HaefligerThurston.Fourier.Slot
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ}
    {x y : Point n→Equiv.Perm (Space ι)}

open ThinArray ThinArray.Slit
variable {I : Type} {a : Weight I} {W W' : Witness a}
    {F G : I→Point n→Equiv.Perm (Space ι)}
    {C : I→Set (Space ι × Space ι)} {K : I→Set (Space ι)}
    {N : ℕ} {e : ι→ℝ} {j : ι} {t : ℝ}

def stripAt (e : ι→ℝ) (j : ι) := {x : Space ι | x j∈Set.Icc (e j) (e j+1)}

omit [Fintype ι] in
lemma included {x : Space ι} (h : x∈stripAt e j) (p : 0<t) :
    x∉beyond e j t := by
  rintro (s|s) <;> linarith [show e j≤x j from h.1,show x j≤e j+1 from h.2]

lemma away {x y : Space ι} (e : ι→ℝ) (p : x∈beyond e j t)
    (q : y∈stripAt e j) : t≤dist x y := by
  have h : t≤|x j-y j| := by
    rcases p with p|p
    · linarith [q.1,neg_le_abs (x j-y j)]
    · linarith [q.2,le_abs_self (x j-y j)]
  rw [dist_eq_norm]
  rw [←Real.norm_eq_abs] at h
  exact h.trans (PiLp.norm_apply_le (x-y) _)

lemma strip_look (e : ι→ℝ) (u : FiniteSlot.Valid x) (v : FiniteSlot.Valid y)
    (p : 0<t) (h : Outside (beyond e j t) x y) :
    FiniteSlot.Look (stripAt e j)
      (FiniteSlot.Plot.normalize x u) (FiniteSlot.Plot.normalize y v) :=
  fun _ h' => h.alignment u v ((beyond_closed ..).isOpen_compl.mem_nhds (included h' p))

namespace Array
variable (x : Array W C F) (y : Array W' C G)

lemma represented :
    Represents (fun t => (x.label.val t).val) (fun i t z => (x.plot i).val t z) :=
  x.based

theorem physical {U : Region a (Space ι)} {w : Witness a} {r : ℝ}
    (hr : 0≤r) (h : ∀ᶠ i in cofinite, Outside (K i) (F i) (G i))
    (e : ∀ᶠ i in cofinite, K i ⊆ U.zone w r i) :
    Physical (X:=seamed a C) U x.label y.label := by
  refine ⟨_,_,x.represented,y.represented,w,r,hr,?_⟩
  filter_upwards [h,e] with i q p
  exact fun t z hz => q.normalized _ _ z (fun v => hz (p v)) _

theorem strip {b : I→ι→ℝ} {i : I→ι}
    (p : 0<t) (h : ∀ᶠ j in cofinite, Outside (beyond (b j) (i j) t) (F j) (G j)) :
    Physical (X:=seamed a C) (exterior a (fun j => stripAt (b j) (i j))) x.label y.label := by
  obtain ⟨r,hr,h₀⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (tendsto_exp_neg_atTop_nhds_zero.eventually_le_const p)).exists
  exact x.physical y (w:=W) hr h (Eventually.of_forall (fun _ _ hx _ hy =>
    h₀.trans (away _ hx hy)))

end Array

end HaefligerThurston.Fourier.Slot
