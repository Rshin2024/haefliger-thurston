import SlitContract

/-!
# The central all-thin subgroup and the contraction homomorphism

After moving to the stronger rate b, a single contraction of the
passive coordinates places a label inside a ball of radius R exp(-b).
The resulting homomorphism then lands in the central group at a.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.Profile
open Rapid Set Filter Metric Real ThinArray.Internal Tail Tail.Bar

variable {I P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {a b : Weight I} {A : Profile I P} {p : ℕ}

def core (I P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] : Profile I P where
  allows _ u R := closedBall 0 (exp (-u)*R)
  grow := fun {_ _ _ _ _} e hr hs => closedBall_subset_closedBall
    (mul_le_mul (exp_le_exp.mpr (neg_le_neg e)) hs hr (exp_pos _).le)
  radial := by
    intro i t R u hu hv z hz
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg hu]
    exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans (mem_closedBall_zero_iff.mp hz)
  central := fun _ _ R hr => ⟨R,hr,Eventually.of_forall fun _ => Set.Subset.rfl⟩

abbrev Central (a : Weight I) (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :=
  (core I P).group a

lemma core_le (A : Profile I P) (a : Weight I) : Central a P ≤ A.group a := by
  rintro x ⟨w,R,hr,hR⟩
  obtain ⟨S,hs,hS⟩ := A.central a w R hr
  refine ⟨w,S,hs,?_⟩
  filter_upwards [hR,hS] with i hi hj
  exact fun z hz => hi z (fun e => hz (hj e))

def includeCore (A : Profile I P) (a : Weight I) : Central a P →* A.group a :=
  Subgroup.inclusion (A.core_le a)

lemma central_ball (x : Central a P) :
    ∃ w : Witness a, Over w (agent x.val).val ∧
      ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ i in cofinite,
        Fixes (closedBall 0 (exp (-w.val i)*R)) ((agent x.val).val i) := by
  obtain ⟨u,h,he⟩ := together x
  obtain ⟨R,hr,hR⟩ := he.support h
  refine ⟨u,h,R,hr,?_⟩
  filter_upwards [hR] with i hi
  apply fixes_le hi
  intro z hz
  rw [mem_closedBall_zero_iff,Prod.norm_def]
  exact max_le (box_iff.mp hz.1).1 (mem_closedBall_zero_iff.mp hz.2)

variable [FiniteDimensional ℝ P]

lemma into_core (V : Gap a b) (x : A.group b) :
    (A.relax V (A.contract b x)).val ∈ Central a P := by
  obtain ⟨u,hu⟩ := arrays_iff.mp (agent x.val).property
  obtain ⟨R,hr,hR⟩ := hu.supports
  let w : Witness a := ⟨b.val,fun i => (b.positive i).le,V.fast.trans V.collar.faster⟩
  let φ := (contraction b P).endpoint ℝ
  have he : (core I P).Held w.val (rechart φ (agent x.val).val) := by
    refine ⟨R,hr,Eventually.of_forall (fun i z hz => ?_)⟩
    apply (φ i).image_fixes (hR i)
    intro h
    have hy := (box_iff.mp h).2
    have e : z.2 = exp (-b.val i) • ((φ i).perm.symm z).2 := by
      have e := endpoint b i ((φ i).perm.symm z)
      change (φ i).perm ((φ i).perm.symm z) = _ at e
      rw [Equiv.apply_symm_apply] at e
      exact congrArg Prod.snd e
    apply hz
    change z.2 ∈ closedBall (0:P) (exp (-b.val i)*R)
    rw [mem_closedBall_zero_iff,e,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left hy (exp_pos _).le
  apply he.mem
  change germAction φ x.val.val = _
  rw [← agent_germ x.val,germAction_apply]

def shrink (A : Profile I P) (V : Gap a b) : A.group b →* Central a P :=
  (((A.group a).subtype.comp (A.relax V)).comp (A.contract b)).codRestrict _ (into_core V)

lemma shrink_factor (A : Profile I P) (V : Gap a b) :
    (A.includeCore a).comp (A.shrink V) = (A.relax V).comp (A.contract b) :=
  MonoidHom.ext fun _ => Subtype.ext rfl

theorem core_onto (hA : A.Realized) (hp : 0 < p)
    (low : ∀ b : Weight I, Vanishes (A.group b) p) :
    Function.Surjective (rmap (A.includeCore a) p) := by
  intro z
  obtain ⟨b,V,u,rfl⟩ := stronger hp z
  refine ⟨rmap (A.shrink V) p u,?_⟩
  rw [rmap_comp,A.shrink_factor,← rmap_comp,contraction_identity hA hp low u]

theorem from_central (hA : A.Realized) (base : ∀ a : Weight I, Vanishes (Central a P) p)
    (a : Weight I) : Vanishes (A.group a) p := by
  apply (vanishes_iff _ _).mpr
  intro n hn hnp
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    have low (b : Weight I) : Vanishes (A.group b) n :=
      (vanishes_iff _ _).mpr (fun k hk le => ih k le b hk (le.trans hnp))
    have := (vanishes_iff _ _).mp (base a) n hn hnp
    exact Function.Surjective.subsingleton (core_onto hA hn low)

end HaefligerThurston.ThinArray.Slit.Profile
