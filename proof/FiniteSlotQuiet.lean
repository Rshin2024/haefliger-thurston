import FiniteSlotEvaluate

/-!
# Quiet gaps and preservation of all the inverse-germ comparisons
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Trees
open Filter Set Metric Topology Diagram Diagram.Grid
open AffinePlot (Param Point domain interpolate mix mix_apply bary corner last)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m k : ℕ} {v : Fin (m+1) → Position E k} {a : List (Weight E)}
  {x y : Plot E k} {p q : E}

def Match (w : Weight E) (p q : E) := ∀ᶠ z in 𝓝 (0:E), w (p+z) = w (q+z)

omit [NormedSpace ℝ E] in
lemma match_tree (h : ∀ w ∈ a, Match w p q) {u : Position E k} (hu : u ∈ trees _ a) :
    ∀ᶠ z in 𝓝 (0:E), u (p+z) = u (q+z) := by
  induction a generalizing u with
  | nil =>
    obtain ⟨j,rfl⟩ := hu
    exact Eventually.of_forall (fun _ => rfl)
  | cons w a ih =>
    rcases hu with ⟨_,rfl⟩|⟨⟨r,s⟩,⟨hr,hs⟩,rfl⟩
    · exact Eventually.of_forall (fun _ => rfl)
    have hm := @ih (fun _ he => h _ (List.mem_cons_of_mem _ he))
    filter_upwards [h w (List.mem_cons_self ..),hm hr,hm hs] with z hz h₁ h₂
    change Bary.mix (w (p+z)) (r (p+z)) (s (p+z)) = Bary.mix (w (q+z)) (r (q+z)) (s (q+z))
    rw [hz,h₁,h₂]

omit [NormedSpace ℝ E] in
lemma match_parameter (h : ∀ w ∈ a, Match w p q) (hv : ∀ i, v i ∈ trees _ a) (s : Point m) :
    ∀ᶠ z : Point m × E in 𝓝 (s,0), parameter v z.1 (p+z.2) = parameter v z.1 (q+z.2) := by
  have e : ∀ᶠ z in 𝓝 (0:E), ∀ i, v i (p+z) = v i (q+z) :=
    eventually_all.mpr (fun i => match_tree h (hv i))
  filter_upwards [(continuous_snd.continuousAt (x:=(s,(0:E)))).eventually e] with z hz
  exact congrArg (fun f => bary f z.1) (funext fun i => congrArg simplex (hz i))

lemma eval_align (h : ∀ w ∈ a, Good w) (hv : ∀ i, v i ∈ trees _ a)
    (hm : ∀ w ∈ a, Match w p q) (he : Align x.val y.val p q)
    (hx : Applied x v) (hy : Applied y v) :
    Align (evaluate x v).val (evaluate y v).val p q := by
  obtain ⟨u,hu,gu⟩ := hx
  obtain ⟨t,ht,gt⟩ := hy
  rw [eval_of hu gu,eval_of ht gt]
  exact (he.graph gu gt (parameter_continuous (fun i => graphical h (hv i)))
    (match_parameter hm hv)).shift _ _

lemma eval_same (h : ∀ w ∈ a, Good w) (hv : ∀ i, v i ∈ trees _ a)
    (he : Align x.val y.val p p) (hx : Applied x v) (hy : Applied y v) :
    Align (evaluate x v).val (evaluate y v).val p p :=
  eval_align h hv (fun _ _ => Eventually.of_forall fun _ => rfl) he hx hy

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma quiet_value (h : ∀ i j, v i p = v j p) (t : Point m) :
    parameter v t p = simplex (v 0 p) := by
  apply Subtype.ext
  have e : (fun i => (simplex (v i p)).val) = fun _ => (simplex (v 0 p)).val :=
    funext fun j => congrArg (fun y => (simplex y).val) (h j 0)
  change mix (fun i => (simplex (v i p)).val) t.val = _
  rw [e,AffinePlot.mix_const]

theorem fixed (h : ∀ i j, v i p = v j p) (t : Point m) : (evaluate x v).val t p = p := by
  classical
  by_cases he : Applied x v
  · obtain ⟨u,hu,gu⟩ := he
    rw [eval_of hu gu]
    change u t ((u (last m)).symm p) = p
    have e (s) : (u s).symm p = (x.val (simplex (v 0 p))).symm p := by
      rw [gu,quiet_value h]
    rw [e,← e t,Equiv.apply_symm_apply]
  rw [evaluate,dite_eq_right he]
  rfl

lemma fixed_align {U : Set E} (hu : ∀ t, ∀ z ∈ U, x.val t z = z) (hp : U ∈ 𝓝 p) :
    Align x.val Plot.base.val p p := by
  intro s
  refine ⟨1,?_⟩
  have ht : Tendsto (fun z : Point k × E => p+z.2) (𝓝 (s,0)) (𝓝 p) := by
    simpa only [Pi.add_apply,add_zero] using!
      (((continuous_const (y:=p)).add continuous_snd).continuousAt (x:=(s,(0:E)))).tendsto
  filter_upwards [ht hp] with z hz
  exact (x.val z.1).symm_apply_eq.mpr (hu _ _ hz).symm

lemma gap {U : Set E} (hp : U ∈ 𝓝 p) (hv : ∀ z ∈ U, ∀ i j, v i z = v j z) :
    Align (evaluate x v).val Plot.base.val p p :=
  fixed_align (fun t z hz => fixed (hv z hz) t) hp

end HaefligerThurston.FiniteSlot.Trees
