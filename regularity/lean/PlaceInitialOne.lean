import PlaceInitialResult

/-!
# The ordinary target with a single initial slot

The zero-address chart is literally the identity on the fitting
domain. An arbitrary positive isotropic compression is represented on
the finite support of the chosen cycle by a compact isotopy.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear.Initial.One
open Rapid ThinArray AffinePlot Set Real Filter Metric Refinement
open ThinArray.Internal (Reachable)
open ThinArray.Internal.Comparison (fromLinear linear_action)
open scoped ContDiff

variable {D P E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n p : ℕ}

def weight : Weight Unit := ⟨fun _ => 1,fun _ => zero_lt_one,fun _ => Set.toFinite _⟩

def rows : Rows weight Unit where
  owner := id
  L := 0
  D := 0
  low _ := le_rfl
  mid _ := le_rfl
  floor _ := zero_le_one
  cap _ := zero_le_one
  growth := single_growth _

lemma reserve : InjOn rows.owner univ := fun _ _ _ _ e => e

def zeroPlan := rows.plan reserve

lemma suitable : zeroPlan.Suitable weight := rows.suitable _

def numbered : Numbered zeroPlan := rows.numbered _

lemma zero_address (i : Unit) : zeroPlan.q i = 0 := by
  change (rows.number univ i:ℝ) = 0
  rw [rows.reserved (mem_univ i),Nat.cast_zero]

lemma zero_scaling : scaling D P (-(0+0)) = ContinuousLinearEquiv.refl ℝ (Space D P) := by
  apply ContinuousLinearEquiv.ext
  funext z
  rw [scaling_apply]
  simp

lemma zero_output {K : ℝ} (hk : 1 ≤ K) (σ : Resident zeroPlan weight D P K n) :
    σ.output suitable hk () = σ.family.val () := by
  apply Plot.ext
  intro t
  let x := σ.sample suitable t
  have h : ∀ j, zeroPlan.owner j = zeroPlan.owner () → j ≠ () → x.val j = 1 :=
    fun j e ne => (ne e).elim
  have e : zeroPlan.gather hk x () = linearChange (scaling D P (-(0+0))) (x.val ()) := by
    have u := Plan.lone hk x () h
    rw [Plan.image,zero_address] at u
    exact u.trans (zero_transform le_rfl (zeroPlan.small ()) (x.property.2 ()))
  rw [zero_scaling] at e
  exact e.trans (Subtype.ext (Equiv.ext fun _ => rfl))

lemma linear_zero {z : (family weight ℝ (D × P)).A}
    (hz : z ∈ (region weight (D × P) zeroPlan.radius).fit n) :
    (ordinaryReader (D:=D) (P:=P) suitable ()).linear z =
      (evaluate weight ℝ (D × P) ()).linear z := by
  apply eq_of_span _ hz
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨K,hK,σ,rfl⟩ := resident_exists (B:=zeroPlan) hx
  rw [Reader.linear_red,Model.Map.linear_red,Reader.value_eq _ hK σ hx]
  exact congrArg Model.red (zero_output hK σ)

theorem canonical (low : Below (D × P) (p+1)) (z : (family weight ℝ (D × P)).complex.H (p+1)) :
    rows.ordinaryValue () low ((slots weight ℝ (D × P)).project.map (p+1) z) =
      (evaluate weight ℝ (D × P) ()).chain.map (p+1) z := by
  refine (rows.ordinary_any suitable numbered rfl rfl rfl () low _).symm.trans ?_
  let V := region weight (D × P) zeroPlan.radius
  let K := ordinaryPacking suitable () (low Unit weight)
  obtain ⟨x,rfl⟩ := V.onto (repairable (plan_window suitable) _ p) z
  obtain ⟨v,rfl⟩ := V.C.cls_surj _ x
  simp only [Assembly.ChainMap.map_cls]
  refine (K.fitting_cycle v).trans ?_
  exact congrArg ((ordinary (Space D P)).complex.cls (p+1))
    (Subtype.ext (linear_zero v.property.1))

lemma reaches (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (t : ℝ) :
    Reachable (fromLinear (homothety E t)) := by
  refine ⟨fun s => fromLinear (homothety E (s*t)),?_,?_,by dsimp only;rw [one_mul]⟩
  · exact ((contDiff_fst.mul contDiff_const).exp).smul contDiff_snd
  · apply Equiv.ext
    intro x
    change exp (0*t) • x = x
    rw [zero_mul,exp_zero,one_smul]

lemma compression (t : ℝ) (z : (ordinary E).complex.H (p+1)) :
    (linearMap (homothety E t)).chain.map (p+1) z = z := by
  apply Eq.trans _ ((reaches E t).ordinary z)
  obtain ⟨v,rfl⟩ := (ordinary E).complex.cls_surj _ z
  rw [Assembly.ChainMap.map_cls,Assembly.ChainMap.map_cls]
  exact congrArg ((ordinary E).complex.cls _) (Subtype.ext (linear_action _ v.val).symm)

lemma slot_formula (z : (ordinary (ℝ × E)).A) :
    (evaluate weight ℝ E ()).linear ((axis weight ℝ E ()).linear z) = z := by
  apply Model.on_gen (f:=(evaluate weight ℝ E ()).linear.comp (axis weight ℝ E ()).linear)
    (g:=AddMonoidHom.id _)
  intro n x
  rw [AddMonoidHom.comp_apply,Model.Map.linear_gen,Model.Map.linear_gen,AddMonoidHom.id_apply]
  exact congrArg (Model.gen (M:=ordinary (ℝ × E))) (Simplex.single_eq weight () x)

theorem ordinary_input (low : Below (D × P) (p+1)) (r : ℝ)
    (z : (ordinary (Space D P)).complex.H (p+1)) :
    rows.ordinaryValue () low ((slots weight ℝ (D × P)).project.map (p+1)
      ((axis weight ℝ (D × P) ()).chain.map (p+1)
        ((linearMap (homothety (Space D P) (-r))).chain.map (p+1) z))) = z := by
  rw [canonical]
  apply Eq.trans _ (compression (-r) z)
  generalize (linearMap (homothety (Space D P) (-r))).chain.map (p+1) z = x
  obtain ⟨v,rfl⟩ := (ordinary (Space D P)).complex.cls_surj _ x
  rw [Assembly.ChainMap.map_cls,Assembly.ChainMap.map_cls]
  exact congrArg ((ordinary (Space D P)).complex.cls _) (Subtype.ext (slot_formula v.val))

end HaefligerThurston.Placement.Linear.Initial.One
