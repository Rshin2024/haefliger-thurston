import FiniteDirect.StripMesh

/-!
# Local formulas on affine probes

A condition on probes that holds near every constant probe holds on
every simplex of sufficiently fine staircase subdivisions. The statement
is uniform for any fixed finite list of chains.
-/
noncomputable section
namespace FiniteOrderTools.FiniteGerms.Above
open Strip AffinePlot AffinePlot.Stairs Refinement.Tuples Filter
open scoped Topology

variable {k m : ℕ} {A B : Type} [AddCommGroup A] [AddCommGroup B]

abbrev Probe (m k : ℕ) := V m → Point k

def Near (P : Probe m k → Prop) :=
  ∀ x : Point k, ∀ᶠ v in 𝓝 (fun _ => x), P v

lemma near_uniform {P : Probe m k → Prop} (h : Near P) :
    ∃ δ > 0, ∀ v : Probe m k, (∀ i j, dist (v i).val (v j).val < δ) → P v := by
  let _ : CompactSpace (Point k) := isCompact_iff_compactSpace.mp (AffinePlot.compact _)
  choose r hr he using fun x => Metric.eventually_nhds_iff.mp (h x)
  let U := fun x => Metric.ball x (r x)
  have cover : Set.univ ⊆ ⋃ x, U x := fun y _ =>
    Set.mem_iUnion.mpr ⟨y,Metric.mem_ball_self (hr y)⟩
  obtain ⟨δ,hδ,hh⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun x => (Metric.isOpen_ball : IsOpen (U x))) cover
  refine ⟨δ,hδ,fun v hv => ?_⟩
  obtain ⟨x,hx⟩ := hh (v 0) (Set.mem_univ _)
  apply he x
  exact (dist_pi_lt_iff (hr _)).mpr fun i => hx (show v i ∈ Metric.ball (v 0) δ from hv i 0)

lemma built_eq {X : Type} {P : List X → Prop} {z : Raw X} {N : ℕ}
    (b : Built word P N z) (f g : Raw X →+ A)
    (e : ∀ v, P v → f (word v) = g (word v)) : f z = g z := by
  induction b with
  | zero => rw [map_zero,map_zero]
  | atom h => exact e _ h
  | neg _ ih => rw [map_neg,ih,map_neg]
  | add _ _ ih ij => rw [map_add,ih,ij,map_add]
  | le _ _ ih => exact ih

lemma mesh_eq (f g : Raw (Point k) →+ A)
    (h : Near (fun v : Probe k k => f (word (List.ofFn v)) = g (word (List.ofFn v)))) :
    ∀ᶠ q in atTop, f (mesh k q (standard k)) = g (mesh k q (standard k)) := by
  obtain ⟨δ,hδ,he⟩ := near_uniform h
  have ht : Tendsto (fun q : ℕ => (k:ℝ) * (1/2:ℝ)^q) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (k:ℝ))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  filter_upwards [ht.eventually (eventually_lt_nhds hδ)] with q hq
  apply built_eq (standard_mesh k q)
  intro l hl
  obtain ⟨v,rfl⟩ := vector_of_length l hl.1
  apply he
  intro i j
  have hr := diameter hl.2 (by positivity) (v i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    (v j) (List.mem_ofFn.mpr ⟨j,rfl⟩)
  rw [List.length_ofFn,Nat.add_sub_cancel] at hr
  exact hr.trans_lt hq

def sumAt (F : Probe k k → A) (q : ℕ) : A := render F (mesh k q (standard k))

lemma render_hom {X : Type} (F : (Fin m → X) → A) (h : A →+ B) (z : Raw X) :
    h (render F z) = render (h ∘ F) z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | of l =>
    change h (render F (word l)) = render _ (word l)
    by_cases e : l.length = m
    · obtain ⟨v,rfl⟩ := vector_of_length l e
      rw [render_vector,render_vector]
      rfl
    rw [render_zero _ e,render_zero _ e,map_zero]

lemma sumAt_hom (F : Probe k k → A) (h : A →+ B) (q : ℕ) :
    h (sumAt F q) = sumAt (h ∘ F) q := render_hom F h _

lemma sumAt_eq {F G : Probe k k → A} (h : Near (fun v => F v = G v)) :
    ∀ᶠ q in atTop, sumAt F q = sumAt G q := by
  apply mesh_eq (render F) (render G)
  intro x
  filter_upwards [h x] with v hv
  rw [render_vector,render_vector,hv]

lemma sumAt_boundary (F : Probe (k+1) (k+1) → A) (G : Probe k (k+1) → B)
    (d : A →+ B)
    (h : Near (fun v => d (F v) =
      ∑ i : Fin (k+2), (-1:ℤ)^i.val • G (v ∘ i.succAbove))) :
    ∀ᶠ q in atTop, d (sumAt F q) =
      ∑ i : Fin (k+2), (-1:ℤ)^i.val • sumAt (fun v => G (bary (facePoints i) ∘ v)) q := by
  have e : Near (fun v : Probe (k+1) (k+1) =>
      (d.comp (render F)) (word (List.ofFn v)) =
        ((render G).comp (boundary _)) (word (List.ofFn v))) := by
    intro x
    filter_upwards [h x] with v hv
    rw [AddMonoidHom.comp_apply,render_vector,hv,AddMonoidHom.comp_apply,
      boundary_word,vector_faces,map_sum]
    simp only [map_zsmul,render_vector,Function.comp_def]
  filter_upwards [mesh_eq _ _ e] with q hq
  rw [sumAt,← AddMonoidHom.comp_apply,hq,AddMonoidHom.comp_apply,mesh_boundary,
    standard_boundary,map_sum,map_sum]
  simp only [map_zsmul,← mesh_affine,render_map,sumAt]

end FiniteOrderTools.FiniteGerms.Above
