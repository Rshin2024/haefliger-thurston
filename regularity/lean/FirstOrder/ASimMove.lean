import FirstOrder.ASim
import FiniteDirect.TransportBased
import TransportCore.PlaceComplexMap

/-! Independent similarities of the slots define a chain automorphism of an array. -/

noncomputable section
namespace HTFirst.A
open FiniteTransport Filter
open FiniteOrderTools.Placement.Linear
open scoped ContDiff Topology

variable {n k : ℕ} {I : Type}

/-- Conjugate a single transport, using the local ambient extension on the original simplex. -/
def simRow (c : E n) (l : ℝ) (hl : 0 < l) (T : Row n k) : Row n k := by
  let A := sim c l hl
  refine ⟨fun a b x => A (T.val a b (A.symm x)), ?_, ?_, ?_, ?_⟩
  · intro a x
    exact (congrArg A (T.property.identity a (A.symm x))).trans (A.apply_symm_apply x)
  · intro a b d x
    rw [A.symm_apply_apply, T.property.composition]
  · obtain ⟨R,hR⟩ := T.property.support
    refine ⟨‖c‖ + l * R, ?_⟩
    intro a b x hx
    have hy : R < ‖A.symm x‖ := by
      apply lt_of_not_ge
      intro h
      apply hx.not_ge
      calc
        ‖x‖ = ‖c + l • A.symm x‖ := congrArg norm (A.apply_symm_apply x).symm
        _ ≤ ‖c‖ + ‖l • A.symm x‖ := norm_add_le _ _
        _ ≤ ‖c‖ + l * R := by
          rw [norm_smul, Real.norm_of_nonneg hl.le]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h hl.le)
    exact (congrArg A (hR a b _ hy)).trans (A.apply_symm_apply x)
  · intro a b x
    obtain ⟨V,hV,G,hG,e⟩ := T.property.smooth a b (A.symm x)
    let F := fun q : Parameters k × Parameters k × E n => (q.1,q.2.1,A.symm q.2.2)
    have hF : ContDiff ℝ FiniteDirect.order F :=
      contDiff_fst.prodMk (contDiff_snd.fst.prodMk
        ((contDiff_snd.snd.sub contDiff_const).const_smul l⁻¹))
    have hA : ContDiff ℝ FiniteDirect.order (A : E n → E n) :=
      contDiff_const.add (contDiff_id.const_smul l)
    refine ⟨F ⁻¹' V,hF.continuous.continuousAt.preimage_mem_nhds hV,
      A ∘ G ∘ F,hA.comp_contDiffOn (hG.comp hF.contDiffOn (fun _ h => h)),?_⟩
    intro s t y hy
    exact congrArg A (e s t (A.symm y) hy)

lemma simRow_apply (c : E n) (l : ℝ) (hl : 0 < l) (T : Row n k)
    (a b : Δ k) (x : E n) :
    (simRow c l hl T).val a b x = sim c l hl (T.val a b ((sim c l hl).symm x)) := rfl

/-- Spatial differentiation cancels the two scalar factors exactly. -/
lemma simRow_fderiv (c : E n) (l : ℝ) (hl : 0 < l) (T : Row n k)
    (a b : Δ k) (x : E n) :
    fderiv ℝ ((simRow c l hl T).val a b) x =
      fderiv ℝ (T.val a b) ((sim c l hl).symm x) := by
  have du : HasFDerivAt ((sim c l hl).symm : E n → E n)
      (l⁻¹ • ContinuousLinearMap.id ℝ (E n)) x :=
    ((hasFDerivAt_id _).sub_const c).const_smul _
  have dt : DifferentiableAt ℝ (T.val a b) ((sim c l hl).symm x) :=
    ((T.property.joint a).spatial b).differentiable (by simp) _
  refine (((dt.hasFDerivAt.comp x du).const_smul l).const_add c).fderiv.trans ?_
  apply ContinuousLinearMap.ext
  intro v
  change l • fderiv ℝ (T.val a b) ((sim c l hl).symm x) (l⁻¹ • v) = _
  rw [map_smul, smul_inv_smul₀ hl.ne']

lemma simRow_bound (c : E n) (l : ℝ) (hl : 0 < l) {T : Row n k}
    {ε : ℝ} (h : Bound T ε) : Bound (simRow c l hl T) ε := by
  intro a b x
  rw [simRow_fderiv]
  exact h a b _

variable (c : I → E n) (l : I → ℝ) (hl : ∀ i, 0 < l i)

def moveArr (T : Arr n I k) : Arr n I k :=
  ⟨fun i => simRow (c i) (l i) (hl i) (T.val i),
    fun ε he => (T.property ε he).mono fun _ hi => simRow_bound _ _ _ hi⟩

def move : Model.Map (X n I) (X n I) where
  f T := moveArr c l hl T
  based k := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    funext a b x
    exact (sim (c i) (l i) (hl i)).apply_symm_apply x
  pull _ _ := rfl

lemma move_apply (T : Arr n I k) (i : I) (a b : Δ k) (x : E n) :
    (((move c l hl).f T).val i).val a b x =
      sim (c i) (l i) (hl i) ((T.val i).val a b ((sim (c i) (l i) (hl i)).symm x)) := rfl

lemma sim_reverse (z : E n) (t : ℝ) (ht : 0 < t) :
    sim (-(t⁻¹ • z)) t⁻¹ (inv_pos.mpr ht) = (sim z t ht).symm := by
  apply Equiv.ext
  intro x
  rw [sim_apply, sim_symm_apply, smul_sub, sub_eq_add_neg, add_comm]

private lemma reverse_move_linear (z : (X n I).A) :
    (move (fun i => -((l i)⁻¹ • c i)) (fun i => (l i)⁻¹) (fun i => inv_pos.mpr (hl i))).linear
      ((move c l hl).linear z) = z := by
  let F := move c l hl
  let G := move (fun i => -((l i)⁻¹ • c i)) (fun i => (l i)⁻¹) (fun i => inv_pos.mpr (hl i))
  apply Model.on_gen (M := X n I) (f := G.linear.comp F.linear) (g := AddMonoidHom.id _) z
  intro m y
  rw [AddMonoidHom.comp_apply, F.linear_gen, G.linear_gen, AddMonoidHom.id_apply]
  apply congrArg (Model.gen (M := X n I) (n := m))
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext a b x
  let A := sim (c i) (l i) (hl i)
  let B := sim (-((l i)⁻¹ • c i)) (l i)⁻¹ (inv_pos.mpr (hl i))
  have hB : B = A.symm := sim_reverse _ _ _
  change B (A ((y.val i).val a b (A.symm (B.symm x)))) = (y.val i).val a b x
  rw [hB, Equiv.symm_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem move_bounds_iff {p : ℕ} (z : (X n I).A) :
    (move c l hl).linear z ∈ (X n I).complex.bounds p ↔ z ∈ (X n I).complex.bounds p := by
  constructor
  · intro h
    let G := move (fun i => -((l i)⁻¹ • c i)) (fun i => (l i)⁻¹) (fun i => inv_pos.mpr (hl i))
    have h' : G.linear ((move c l hl).linear z) ∈ (X n I).complex.bounds p :=
      G.chain.onBounds p h
    rwa [reverse_move_linear] at h'
  · exact (move c l hl).chain.onBounds p

end HTFirst.A
