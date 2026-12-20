import FullSlotStage
import ThinPlotSet

/-!
# Splicing smooth cofinite representatives on arbitrary sets of slots

Observe the two plots at selectors extended by the last parameter
in complementary coordinates. Their product reads the desired plot
at each slot. Smoothness follows by splicing the two joint extensions.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Paste
open Placement.Linear (Model)
open ThinArray ThinArray.Slit Set Filter
open AffinePlot (Point last)

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a : Weight I} {X : Medium a E} {n : ℕ} {w : Witness a}

def selectTime (S : Set I) (t : Choice I n) := splice S t (fun _ => last n)

lemma select_last (S : Set I) (n : ℕ) :
    selectTime S (fun _ => last n) = fun _ => last n := by
  funext i
  by_cases hi : i ∈ S
  · exact splice_mem hi _ _
  exact splice_out hi _ _

omit [CompleteSpace E] in
lemma ext_splice {d e : I → Point n → E → E} (h : Extension w d) (k : Extension w e)
    (S : Set I) : Extension w (splice S d e) := by
  obtain ⟨u,hu,hx⟩ := h
  obtain ⟨v,hv,hy⟩ := k
  refine ⟨_,hu.splice hv S,?_⟩
  filter_upwards [hx,hy] with i hi hj
  by_cases he : i ∈ S
  · rw [splice_mem he,splice_mem he];exact hi
  rw [splice_out he,splice_out he];exact hj

def product (S : Set I) (x y : X.Plot n) (t : Choice I n) :=
  x.val (selectTime S t) * y.val (selectTime Sᶜ t)

lemma last_zero {x : X.Plot n} {d : I → Point n → E → E}
    (h : Witnessed w (fun t => (x.val t).val) d) :
    ∀ᶠ i in cofinite, ∀ z, z + d i (last n) z = z := by
  have e := h.2 (fun _ => last n)
  simp only [x.based,Subgroup.coe_one] at e
  filter_upwards [e,Describes.one a E] with i hi hj
  exact fun z => (hi z).symm.trans (hj z)

lemma splice_reads (S : Set I) {x y : X.Plot n} {f g : I → Point n → E → E}
    (h : Represents (fun t => (x.val t).val) f) (k : Represents (fun t => (y.val t).val) g)
    (e : ∀ᶠ i in cofinite, ∀ z, f i (last n) z = z)
    (r : ∀ᶠ i in cofinite, ∀ z, g i (last n) z = z) :
    Represents (fun t => (product S x y t).val) (splice S f g) := by
  intro t
  apply ((h (selectTime S t)).mul (k (selectTime Sᶜ t))).congr
  filter_upwards [e,r] with i hi hj
  intro z
  by_cases he : i ∈ S
  · simp only [selectTime,splice_mem he,splice_out (show i ∉ Sᶜ from fun k => k he),hj]
  simp only [selectTime,splice_out he,splice_mem (show i ∈ Sᶜ from he),hi]

lemma product_smooth (S : Set I) (x y : X.Plot n) :
    SmoothFamily (fun t => (product S x y t).val) := by
  obtain ⟨w,d,h⟩ := x.good
  obtain ⟨v,e,k⟩ := y.good
  refine ⟨_,_,ext_splice (h.1.relax (w.left v)) (k.1.relax (w.right v)) S,?_⟩
  have he := splice_reads S (x:=x) (y:=y) (f:=fun i t z => z+d i t z)
    (g:=fun i t z => z+e i t z) h.2 k.2 (last_zero h) (last_zero k)
  intro t
  apply (he t).congr
  refine Eventually.of_forall ?_
  intro i z
  by_cases hi : i ∈ S
  · rw [splice_mem hi,splice_mem hi]
  rw [splice_out hi,splice_out hi]

def plot (S : Set I) (x y : X.Plot n) : X.Plot n where
  val := product S x y
  good := product_smooth S x y
  based := by rw [product,select_last,select_last,x.based,y.based,one_mul]

end HaefligerThurston.FiniteSlot.Paste
