import FiniteDirect.Order
import FiniteDirect.AboveCompatible
import FiniteDirect.AboveData
import FiniteDirect.PlaqueUniform
import FiniteDirect.PlaqueChartsToLocal

/-!
# Short Cʳ transport coordinates

Near a pair of coincident parameters, transporting to a fixed parameter
is a local Cʳ diffeomorphism at the spatial origin. Its derivative varies
continuously, including at corners of the parameter simplex.
-/
noncomputable section
namespace FiniteOrderTools.FiniteGerms.Above
open Filter Hur
open FiniteTransport (Data Parameters)
open FiniteTransport.Plaque (ChartData Regular Flat)
open FiniteTransport.Box (Valid unitRegion)
open scoped Topology ContDiff

variable {n k : ℕ} {T : Data n k} {a b : S k} {z : Model n}

lemma origin_in (n : ℕ) : (0 : Model n) ∈ (unitRegion n).K :=
  fun _ => ⟨neg_nonpos.mpr zero_le_one,zero_le_one⟩

variable [FiniteDirect.Regularity]

def raw (T : Data n k) (p : S k × S k × Model n) := T p.1 p.2.1 p.2.2

lemma raw_cont (h : Regular T a b z) : ContinuousAt (raw T) (a,b,z) := by
  obtain ⟨W,hW,G,hG,e⟩ := h
  let L (p : S k × S k × Model n) := (p.1.val,p.2.1.val,p.2.2)
  have hl : Continuous L := by fun_prop
  have hc : ContinuousAt G (L (a,b,z)) := hG.continuousOn.continuousAt hW
  apply (hc.comp hl.continuousAt).congr_of_eventuallyEq
  filter_upwards [hl.continuousAt.preimage_mem_nhds (x:=(a,b,z)) hW] with p hp
  exact (e p.1 p.2.1 p.2.2 hp).symm

def spatial (T : Data n k) (p : S k × S k) := fderiv ℝ (T p.1 p.2) 0

lemma spatial_cont (h : Regular T a b 0) : ContinuousAt (spatial T) (a,b) := by
  obtain ⟨W,hW,G,hG,e⟩ := h
  let L (p : S k × S k) := (p.1.val,p.2.val,(0:Model n))
  let J := (ContinuousLinearMap.inr ℝ (Parameters k) (Parameters k × Model n)).comp
    (ContinuousLinearMap.inr ℝ (Parameters k) (Model n))
  have hl : Continuous L := by fun_prop
  have hc : ContDiffAt ℝ FiniteDirect.order G (L (a,b)) := hG.contDiffAt hW
  have hd := (hc.continuousAt_fderiv (by simp)).comp hl.continuousAt
  apply (hd.clm_comp (continuousAt_const (y:=J))).congr_of_eventuallyEq
  have hm : L (a,b) ∈ interior W := mem_interior_iff_mem_nhds.mpr hW
  filter_upwards [(isOpen_interior.preimage hl).mem_nhds (x:=(a,b)) hm] with p hp
  have h₀ : W ∈ 𝓝 (L p) := mem_interior_iff_mem_nhds.mp hp
  let l (x : Model n) := (p.1.val,p.2.val,x)
  have h₁ : HasFDerivAt l J 0 :=
    (hasFDerivAt_prodMk_right p.1.val (p.2.val,(0:Model n))).comp 0
      (hasFDerivAt_prodMk_right p.2.val 0)
  have h₂ : DifferentiableAt ℝ G (l 0) := (hG.contDiffAt h₀).differentiableAt (by simp)
  have eq : T p.1 p.2 =ᶠ[𝓝 0] G ∘ l := by
    filter_upwards [h₁.continuousAt.preimage_mem_nhds h₀] with x hx
    exact (e p.1 p.2 x hx).symm
  exact (h₂.hasFDerivAt.comp 0 h₁).congr_of_eventuallyEq eq |>.fderiv

lemma diagonal (h : Valid (unitRegion n) T) : Diagonal T := by
  intro x
  obtain ⟨φ,ψ,u⟩ := h.chart x 0 (origin_in n)
  let p (y : S k × Model n) := (y.1,x,y.2)
  have hp : Continuous p := by fun_prop
  have he : raw T (p (x,0)) = 0 := u.identity
  have a : ContinuousAt (raw T) (p (x,0)) := raw_cont u.regular
  have b := (a.comp (f:=p) (x := (x,0)) hp.continuousAt).tendsto
  rw [Function.comp_apply,he] at b
  exact b

lemma diagonal_id (h : Valid (unitRegion n) T) (a : S k) :
    T a a =ᶠ[𝓝 0] id := by
  obtain ⟨φ,ψ,u⟩ := h.chart a 0 (origin_in n)
  filter_upwards [u.transport_along (tendsto_const_nhds (x:=a)) tendsto_const_nhds
      (tendsto_id (x:=𝓝 (0:Model n))),
    u.inverse_along tendsto_const_nhds (tendsto_id (x:=𝓝 (0:Model n)))] with x he hi
  exact he.trans hi.2

lemma diagonal_unit (h : Valid (unitRegion n) T) (a : S k) :
    IsUnit (spatial T (a,a)) := by
  have e : spatial T (a,a) = 1 :=
    (diagonal_id h a).fderiv_eq.trans fderiv_id
  rw [e]
  exact isUnit_one

end FiniteOrderTools.FiniteGerms.Above
