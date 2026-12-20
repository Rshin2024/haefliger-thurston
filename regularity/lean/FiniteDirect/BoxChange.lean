import FiniteDirect.Order
import FiniteDirect.BoxReading
import FiniteDirect.FoldChart

/-!
# Changing the spatial coordinates of a transport germ

An open chart is sufficient. Outside its domain the formula is
extended by the identity. Smoothness at the frontier will only be
used when the other transport is horizontal there.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Box
open Plaque Filter
open scoped Topology ContDiff

variable {n k m j : ℕ} {R S : Region n} {T U W : Data n k}

open FiniteOrderTools Strip

open FiniteOrderTools.FiniteGerms (Chart derivative germ)
namespace Change
variable (f : Chart (E n)) {a : Δ k} {x : E n} 

open scoped Classical in
def wrap (f : Chart (E n)) (T : Data n k) : Data n k :=
  fun a b x => if x ∈ f.map.source then f.map.symm (T a b (f.map x)) else x

lemma wrap_apply (T : Data n k) (a b : Δ k) (hx : x ∈ f.map.source) :
    wrap f T a b x = f.map.symm (T a b (f.map x)) := by
  simp only [wrap,ite_eq_left hx]

lemma wrap_out (T : Data n k) (a b : Δ k) (hx : x ∉ f.map.source) :
    wrap f T a b x = x := by simp only [wrap,ite_eq_right hx]

abbrev Tests (n k : ℕ) := Δ k × Δ k × E n

def atPt (a : Δ k) (x : E n) : Tests n k := (a,a,x)

def eval (T : Data n k) (p : Tests n k) := T p.1 p.2.1 p.2.2

lemma tend (h : ChartAt T a x) : Tendsto (eval T) (𝓝 (atPt a x)) (𝓝 x) := by
  obtain ⟨φ,ψ,c⟩ := h
  have u := tendsto_id (α:=Tests n k) (x:=𝓝 (atPt a x))
  have v := c.tendsto_phi u.fst_nhds u.snd_nhds.snd_nhds
  exact (c.tendsto_psi u.snd_nhds.fst_nhds v).congr' (c.transport.mono fun _ e => e.symm)

lemma input (a : Δ k) (hx : x ∈ f.map.source) :
    Tendsto (fun p : Tests n k => (p.1,p.2.1,f.map p.2.2)) (𝓝 (atPt a x))
      (𝓝 (atPt a (f.map x))) :=
  (continuous_fst.tendsto _).prodMk_nhds ((continuous_snd.fst.tendsto _).prodMk_nhds
    ((f.map.continuousAt hx).tendsto.comp (continuous_snd.snd.tendsto _)))

lemma inside (a : Δ k) (hx : x ∈ f.map.source) :
    ∀ᶠ p in 𝓝 (atPt a x), p.2.2 ∈ f.map.source :=
  (continuous_snd.snd.tendsto _).eventually (f.map.open_source.eventually_mem hx)

lemma carry (hx : x ∈ f.map.source) (ht : Here T U a (f.map x)) :
    Here (wrap f T) (wrap f U) a x := by
  filter_upwards [inside f a hx,(input f a hx).eventually ht] with p hp he
  rw [wrap_apply f _ _ _ hp,wrap_apply f _ _ _ hp]
  exact congrArg f.map.symm he

lemma horizontal (hx : x ∈ f.map.source)
    (ht : Here T (Plaque.constant n k) a (f.map x)) :
    Here (wrap f T) (Plaque.constant n k) a x := by
  filter_upwards [inside f a hx,(input f a hx).eventually ht] with p hp he
  rw [wrap_apply f _ _ _ hp]
  exact (congrArg f.map.symm he).trans (f.map.left_inv hp)

lemma carries_near (hx : x ∈ f.map.source) (h : ChartAt T a (f.map x)) :
    Tendsto (eval (wrap f T)) (𝓝 (atPt a x)) (𝓝 x) := by
  have he := (f.map.symm.continuousAt (f.map.map_source hx)).tendsto.comp
    ((tend h).comp (input f a hx))
  rw [f.map.left_inv hx] at he
  exact he.congr' ((inside f a hx).mono fun _ hw => (wrap_apply f _ _ _ hw).symm)

lemma round (hx : x ∈ f.map.target) (h : ChartAt T a x) :
    Here (wrap f.inverse (wrap f T)) T a x := by
  have he := (tend h).eventually (f.map.open_target.eventually_mem hx)
  filter_upwards [inside f.inverse a hx,he] with p hp ht
  rw [wrap_apply f.inverse _ _ _ hp]
  change f.map (wrap f T p.1 p.2.1 (f.map.symm p.2.2)) = _
  rw [wrap_apply f _ _ _ (f.map.map_target hp),f.map.right_inv hp]
  exact f.map.right_inv ht

end Change

end FiniteTransport.Box
