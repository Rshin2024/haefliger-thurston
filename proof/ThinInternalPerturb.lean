import ThinInternalLocal

/-!
# Triviality of rapidly small changes of frame on compact sets

This argument only uses the forward displacement to localize the
conjugator on the finitely many labels of a tail cycle.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal
open Rapid Real Filter Metric Set Tail Tail.Bar Placement.Linear
open scoped ContDiff

variable {I E D P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {a : Weight I} {F : I → Spatial E} {φ : I → Spatial (D × P)} {p : ℕ}

def displacement (F : I → Spatial E) := fun i z => (F i).perm z - z

structure Small (a : Weight I) (F : I → Spatial E) : Prop where
  direct : LocalRapid a.val (displacement F)
  inverse : LocalRapid a.val (displacement (fun i => (F i).rev))

lemma displacement_id (F : I → Spatial E) : (fun i => displacement F i + id) =
    (fun i => ⇑(F i).perm) := funext fun _ => funext fun _ => sub_add_cancel _ _

lemma small_jets (h : LocalRapid a.val (displacement F)) {R : ℝ} (hr : 0 ≤ R) :
    Jets a.val (fun _ => closedBall (0:E) R) (fun i => ⇑(F i).perm) := by
  rw [← displacement_id]
  exact (h.jets (fun i => (a.positive i).le) hr).add (Jets.identity _ _) (fun i => (a.positive i).le)

lemma Small.cost (h : Small a F) : Cost a.val F := by
  apply cost_from_jets (fun _ hr => small_jets h.direct hr)
  intro R hr
  obtain ⟨d,hd,he⟩ := h.direct.bounds R hr 0
  obtain ⟨C,hC,hc⟩ := rate_bounded (fun i => (a.positive i).le) hd
  apply (small_jets h.inverse (add_nonneg hC hr)).restrict
  rintro i _ ⟨x,hx,rfl⟩
  rw [mem_closedBall_zero_iff]
  exact (norm_le_norm_sub_add ((F i).perm x) x).trans
    (add_le_add (((he i x hx).value).trans (hc i)) (mem_closedBall_zero_iff.mp hx))

lemma Small.motion (h : Small a φ) : Motion a φ where
  cost := h.cost
  adapt w := by
    obtain ⟨r,hr⟩ := h.direct.improve
    let v := w.meet r
    have hv : LocalRapid v.val (displacement φ) :=
      hr.relax (Eventually.of_forall (w.right r))
    refine ⟨v,w.left r,?_⟩
    intro R hR
    refine ⟨R+1,by positivity,?_⟩
    filter_upwards [hv.small v.diverge hR] with i hi
    intro z hz
    have he := box_le (w.left r i) hR le_rfl hz
    apply box_slack (v.nonneg i) he
    rw [dist_eq_norm]
    exact hi _ (box_ball (w.nonneg i) hR hz)

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] in
lemma label_cap (s : List (tails a D P)) :
    ∃ w : Witness a, ∃ R : ℝ, 0 ≤ R ∧
      ∀ x ∈ s, ∀ i, Fixes (box D P (w.val i) R) ((agent x).val i) := by
  classical
  obtain ⟨w,hw⟩ := arrays_common a (s.map agent).toFinset
  have hz (x) (hx : x ∈ s) := (hw _ (List.mem_toFinset.mpr (List.mem_map_of_mem hx))).supports
  choose! r hr he using hz
  obtain ⟨R,hR⟩ := (s.finite_toSet.image r).exists_le
  exact ⟨w,max 0 R,le_max_left ..,fun x hx i => fixes_le (he x hx i)
    (box_le le_rfl (hr x hx) ((hR _ ⟨x,hx,rfl⟩).trans (le_max_right ..)))⟩

theorem small_conjugator (g : Motion a φ) (h : LocalRapid a.val (displacement φ))
    (s : List (tails a D P)) : ∃ t : tails a D P, ∀ x ∈ s, t * x * t⁻¹ = g.induce x := by
  obtain ⟨c,hc⟩ := h.improve
  obtain ⟨w,R,hr,hR⟩ := label_cap s
  let v := w.meet c
  have hv : LocalRapid v.val (displacement φ) := hc.relax (Eventually.of_forall (w.right c))
  obtain ⟨t,ht⟩ := hv.localize hr
  refine ⟨embed v t,?_⟩
  intro x hx
  apply Subtype.ext
  change t.val * x.val * t.val⁻¹ = germAction φ x.val
  have ex : x.val = germ (agent x).val := congrArg Subtype.val (agent_eq x).symm
  rw [ex,← row_eq,germAction_apply,← map_inv,← map_mul,← map_mul,germ_eq]
  filter_upwards [ht] with i hi
  have e (z) (hz : z ∈ box D P (v.val i) R) : (φ i).perm z = (row t i).val z := by
    change (φ i).perm z = Rapid.act (row t i) z
    rw [hi z hz,displacement,add_sub_cancel]
  apply Subtype.ext
  exact Region.agree_conj (x:=(row t i).val) (y:=(φ i).perm) (z:=((agent x).val i).val)
    e (fixes_le (hR x hx i) (box_le (w.left c i) hr le_rfl))

theorem Small.trivial_tail (h : Small a φ) (z : ReducedH (tails a D P) p) :
    rmap h.motion.induce p z = z := by
  have e := local_conjugate (f:=MonoidHom.id _) (g:=h.motion.induce)
    (small_conjugator h.motion h.direct) z
  rw [← e]
  obtain ⟨v,rfl⟩ := cls_surj _ _ z
  rw [rmap_cls]
  exact congrArg (cls _ _) (Subtype.ext (push_id v.val))

theorem Small.trivial_smooth (h : Small a φ) (low : Lower a D P (p+1))
    (ho : ∀ i, Reachable (φ i)) (z : (family a D P).complex.H (p+1)) :
    h.motion.simplices.chain.map (p+1) z = z :=
  h.motion.smooth_invariance low ho h.trivial_tail z

end HaefligerThurston.ThinArray.Internal
