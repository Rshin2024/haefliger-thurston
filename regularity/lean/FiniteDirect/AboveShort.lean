import FiniteDirect.Order
import FiniteDirect.AboveRegular
import FiniteDirect.AboveSing

/-!
# Every sufficiently small affine probe carries short coordinates
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.Above
open Filter Hur Strip AffinePlot
open FiniteTransport (Data)
open FiniteTransport.Plaque (ChartData Regular Flat)
open FiniteTransport.Box (Valid unitRegion)
open scoped Topology ContDiff

variable {n k m : ℕ} {T : Data n k}

structure Short (T : Data n k) (a b : S k) : Prop where
  regular : Regular T a b 0
  invertible : IsUnit (spatial T (a,b))
  rule : ∀ᶠ p : S k × Model n in 𝓝 (a,0), Flat T p.1 a b p.2

lemma near_short (h : Valid (unitRegion n) T) (a : S k) :
    ∀ᶠ p : S k × S k in 𝓝 (a,a), Short T p.1 p.2 := by
  obtain ⟨φ,ψ,g⟩ := h.chart a 0 (origin_in n)
  have A : Continuous (fun p : S k × S k => (p.1,p.2,(0:Model n))) := by fun_prop
  have B : Continuous (fun p : S k × S k => (p.1,p.1,p.2,(0:Model n))) := by fun_prop
  have ev := (B.tendsto (a,a)).eventually (eventually_eventually_nhds.mpr g.flat)
  filter_upwards [(A.tendsto (a,a)).eventually g.regular.eventually,
    (spatial_cont g.regular).eventually (Units.isOpen.eventually_mem (diagonal_unit h a)),ev]
    with p hp hu he
  refine ⟨hp,hu,?_⟩
  have c : Continuous (fun z : S k × Model n => (z.1,p.1,p.2,z.2)) := by fun_prop
  exact (c.tendsto (p.1,0)).eventually he

omit [FiniteDirect.Regularity] in
lemma small_probes (P : S k → S k → Prop)
    (h : ∀ a, ∀ᶠ p : S k × S k in 𝓝 (a,a), P p.1 p.2) (m : ℕ) :
    Near (fun v : Probe m k => ∀ (t : S m) i, P (bary v t) (v i)) := by
  intro a
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp (h a)
  filter_upwards [Metric.ball_mem_nhds (fun _ : V m => (a : Point k)) (half_pos hr)] with v hv
  have hu := (dist_pi_lt_iff (half_pos hr)).mp hv
  intro t i
  apply he (y:=(bary v t,v i))
  rw [Prod.dist_eq,max_lt_iff]
  refine ⟨?_,(hu i).trans (half_lt_self hr)⟩
  rw [dist_comm]
  exact (Stairs.bary_near a t (fun j => le_of_lt (dist_comm (v j) a ▸ hu j))).trans_lt
    (half_lt_self hr)

def shortMap (T : Data n k) (v : Probe m k) (i : V m) (t : S m) :=
  T (bary v t) (v i)

def GoodProbe (T : Data n k) (v : Probe m k) : Prop :=
  ∀ (t : S m) i, Short T (bary v t) (v i)

lemma good_probes (h : Valid (unitRegion n) T) (m : ℕ) :
    Near (fun v : Probe m k => GoodProbe T v) :=
  small_probes _ (near_short h) m

lemma regular_local {a b : S k} (h : Short T a b) : Local (T a b) := by
  apply local_of_unit _ h.invertible
  have l : Continuous (fun z : Model n => (a,b,z)) := by fun_prop
  filter_upwards [(l.tendsto 0).eventually h.regular.eventually] with z hz
  exact hz.spatial

lemma GoodProbe.restrict {v : Probe m k} (hv : GoodProbe T v)
    {l : ℕ} (u : V l → V m) : GoodProbe T (v ∘ u) := by
  intro t i
  have e : bary (v ∘ u) t = bary v (indexMap u t) :=
    (ContinuousMap.congr_fun (affine_precomp v u) t).symm
  rw [e]
  exact hv _ _

lemma GoodProbe.compatible {v : Probe m k} (hv : GoodProbe T v) (i : V m) :
    Compatible (along T (affineMap v)) Set.univ (shortMap T v i) where
  localAt t _ := regular_local (hv t i)
  target t _ := by
    let F (p : S m) := (affineMap v p,v i,(0:Model n))
    have c : Continuous F := (affineMap v).continuous.prodMk continuous_const
    have h : ContinuousAt (raw T) (F t) := raw_cont (hv t i).regular
    exact h.comp (f:=F) (x:=t) c.continuousAt
  linear t _ := by
    let F (p : S m) := (affineMap v p,v i)
    have c : Continuous F := (affineMap v).continuous.prodMk continuous_const
    have h : ContinuousAt (spatial T) (F t) := spatial_cont (hv t i).regular
    exact h.comp (f:=F) (x:=t) c.continuousAt
  carries t _ := by
    have e := (hv t i).rule
    erw [nhds_prod_eq] at e
    exact ((affineMap v).continuous.tendsto t).eventually e.curry

end FiniteOrderTools.FiniteGerms.Above
