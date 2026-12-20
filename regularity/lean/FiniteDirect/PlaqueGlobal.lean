import FiniteDirect.Order
import FiniteDirect.PlaqueQuotient
import FiniteDirect.PlaqueRepresentative
import FiniteDirect.PlaqueChartsFromLocal
import FiniteDirect.PlaqueChartsToLocal

/-! Compatibility of true germwise data with a single representative.
Only the pointwise germ, not the chosen representative, enters equality. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Plaque
open Filter
open scoped Topology ContDiff
variable {k n : ℕ} {T U : Data n k} {r : ℝ}

variable {a : Δ k} {x : E n}

omit [FiniteDirect.Regularity] in
lemma Here.refl (T : Data n k) (a : Δ k) (x : E n) : Here T T a x :=
  Eventually.of_forall fun _ => rfl

omit [FiniteDirect.Regularity] in
lemma Here.symm (h : Here T U a x) : Here U T a x :=
  Filter.Eventually.mono h fun _ e => e.symm

omit [FiniteDirect.Regularity] in
lemma Here.trans {V : Data n k} (h : Here T U a x) (j : Here U V a x) : Here T V a x :=
  (Filter.Eventually.and h j).mono fun _ e => e.1.trans e.2

lemma Here.chart (h : Here T U a x) (e : ChartAt T a x) : ChartAt U a x := by
  obtain ⟨φ,ψ,d⟩ := e
  exact ⟨φ,ψ,d.congr h⟩

omit [FiniteDirect.Regularity] in
lemma Here.pull {m : ℕ} (v : Fin (m+1) → Fin (k+1)) {z : Δ m}
    (h : Here T U (stdSimplex.map v z) x) : Here (restrict v T) (restrict v U) z x := by
  have c := stdSimplex.continuous_map (S:=ℝ) v
  have d : Continuous (fun p : Δ m × Δ m × E n =>
      (stdSimplex.map v p.1,stdSimplex.map v p.2.1,p.2.2)) :=
    (c.comp continuous_fst).prodMk
      ((c.comp (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))
  exact (d.tendsto (z,z,x)).eventually h

lemma local_representative (d : Field n k) :
    ∃ T : Data n k, Local T ∧ Represents d T := by
  obtain ⟨R,s,h⟩ := representative d
  exact ⟨R,local_of_charts s fun a x => (h a x).symm.chart (d.chart _ _),h⟩

theorem global_transport (d : Field n k) :
    ∃! T : Data n k, Valid T ∧ Represents d T := by
  obtain ⟨R,h,e⟩ := local_representative d
  obtain ⟨V,v,g⟩ := extend h
  refine ⟨V,⟨v,fun a x => Here.trans (g.symm a x) (e a x)⟩,?_⟩
  intro U hu
  exact unique hu.1 v fun a x => ((hu.2 a x).trans (e a x).symm).trans (g a x)

def restrictField {m : ℕ} (v : Fin (m+1) → Fin (k+1)) (d : Field n k) : Field n m where
  maps a x := restrict v (d.maps (stdSimplex.map v a) x)
  chart a x := by
    obtain ⟨T,h,e⟩ := local_representative d
    exact ((e _ x).pull v).chart ((local_pull v h).chartAt a x)
  agreement a x := by
    have c := stdSimplex.continuous_map (S:=ℝ) v
    have q : Continuous (fun p : Δ m × E n => (stdSimplex.map v p.1,p.2)) :=
      (c.comp continuous_fst).prodMk continuous_snd
    filter_upwards [(q.tendsto (a,x)).eventually (d.agreement _ _)] with z hz
    exact Here.pull v hz
  exterior := by
    obtain ⟨R,h⟩ := d.exterior
    exact ⟨R,fun _ x e => Here.pull v (h _ x e)⟩

lemma Represents.map {m : ℕ} {d : Field n k} (h : Represents d T)
    (v : Fin (m+1) → Fin (k+1)) : Represents (restrictField v d) (restrict v T) :=
  fun _ x => Here.pull v (h _ x)

def fromLocal (T : Data n k) (h : Local T) : Field n k where
  maps _ _ := T
  chart := h.chartAt
  agreement _ _ := Eventually.of_forall fun _ => Here.refl _ _ _
  exterior := by
    obtain ⟨R,e⟩ := h.support
    refine ⟨R,fun a x hx => ?_⟩
    have c : Continuous (fun p : Δ k × Δ k × E n => ‖p.2.2‖) := by fun_prop
    filter_upwards [(c.tendsto (a,a,x)).eventually (lt_mem_nhds hx)] with z hz
    exact e _ _ _ hz

lemma canonical (T : Data n k) (h : Local T) : Represents (fromLocal T h) T :=
  fun _ _ => Here.refl _ _ _

end FiniteTransport.Plaque
