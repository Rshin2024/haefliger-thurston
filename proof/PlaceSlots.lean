import PlaceMasks

/-!
# The projected family complex for actual smooth arrays

A homogeneous simultaneous chain is already an integral sum of
differences from the constant simplex. Its free labels therefore
supply the raw section used in the finite cancellation argument.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear
open Model ThinArray AffinePlot Refinement FreeAbelianGroup

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {a : Weight I} {n : ℕ}

abbrev fixedLabel (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] := Σ n, (ordinary (D × P)).obj n

def label (z : Σ n, (family a D P).obj n) (i : I) : fixedLabel D P :=
  ⟨z.1,(evaluate a D P i).f z.2⟩

lemma label_inj (i : I) : Function.Injective (label (a:=a) (D:=D) (P:=P)) := by
  rintro ⟨n,x⟩ ⟨m,y⟩ e
  have he : n = m := congrArg Sigma.fst (congrFun e i)
  subst m
  have hs : x = y := by
    apply Simplex.ext
    intro j
    exact eq_of_heq (Sigma.mk.inj (congrFun e j)).2
  rw [hs]

def encode : (family a D P).A →+ FreeAbelianGroup (I → fixedLabel D P) :=
  FreeAbelianGroup.map label

lemma encode_gen (σ : (family a D P).obj n) :
    encode (gen σ) = of (label ⟨n,σ⟩) :=
  FreeAbelianGroup.map_of _ _

lemma encode_inj (i : I) : Function.Injective (encode (a:=a) (D:=D) (P:=P)) := by
  let f := label (a:=a) (D:=D) (P:=P)
  have hs : Function.Injective f := label_inj i
  let x₀ := (⟨0,(family a D P).base 0⟩ : Σ n, (family a D P).obj n)
  let _ : Nonempty (Σ n, (family a D P).obj n) := ⟨x₀⟩
  apply Function.LeftInverse.injective (g:=FreeAbelianGroup.map (Function.invFun f))
  intro z
  change FreeAbelianGroup.map _ (FreeAbelianGroup.map f z) = z
  have e : Function.invFun f ∘ f = id := funext (Function.leftInverse_invFun hs)
  rw [Assembly.Patterns.map_map,e]
  exact FreeAbelianGroup.map_id_apply _

def readSlots : (family a D P).A →+ (I → (ordinary (D × P)).A) :=
  AddMonoidHom.pi (fun i => (evaluate a D P i).linear)

lemma readSlots_gen (σ : (family a D P).obj n) (i : I) :
    readSlots (gen σ) i = gen ((evaluate a D P i).f σ) := Map.linear_gen _ _

lemma read_encode (z : (family a D P).A) (i : I) :
    Assembly.Patterns.read i (encode z) = readSlots z i := by
  apply on_gen (f:=(Assembly.Patterns.read i).comp encode) (g:=(evaluate a D P i).linear)
  intro n x
  rw [AddMonoidHom.comp_apply,encode_gen,Map.linear_gen]
  exact FreeAbelianGroup.map_of _ _

private lemma map_value {X Y : Type} (f : X → Y) (x : X) :
    FreeAbelianGroup.map f (of x) = of (f x) := FreeAbelianGroup.map_of _ _

lemma encode_mask (U : Set I) {z : (family a D P).A} (hz : z ∈ (family a D P).block n) :
    encode ((mask a D P U).linear z) =
      FreeAbelianGroup.map (Assembly.Patterns.rawCut (⟨n,Plot.constant⟩ : fixedLabel D P) U)
        (encode z) := by
  apply eq_of_span (f:=encode.comp (mask a D P U).linear)
    (g:=(FreeAbelianGroup.map (Assembly.Patterns.rawCut ⟨n,Plot.constant⟩ U)).comp encode) _ hz
  rintro _ ⟨x,rfl⟩
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Map.linear_gen,encode_gen,encode_gen,
    map_value]
  apply congrArg FreeAbelianGroup.of
  funext i
  change (⟨n,(Simplex.mask U x).val i⟩ : fixedLabel D P) =
    Assembly.Patterns.rawCut _ _ _ _
  classical
  by_cases hi : i ∈ U
  · rw [Simplex.mask_mem hi,Assembly.Patterns.rawCut,ite_eq_left hi];rfl
  · rw [Simplex.mask_out hi,Assembly.Patterns.rawCut,ite_eq_right hi]

lemma read_mask (U : Set I) {z : (family a D P).A} (hz : z ∈ (family a D P).grade n) :
    readSlots ((mask a D P U).linear z) = Assembly.clip U (readSlots z) := by
  apply eq_of_span (f:=readSlots.comp (mask a D P U).linear) (g:=(Assembly.clip U).comp readSlots) _ hz
  rintro _ ⟨x,rfl⟩
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Map.linear_red]
  funext i
  change (evaluate a D P i).linear (red ((mask a D P U).f x)) = _
  rw [Map.linear_red]
  classical
  by_cases hi : i ∈ U
  · rw [Assembly.clip_apply,ite_eq_left hi]
    change red ((evaluate a D P i).f _) = (evaluate a D P i).linear (red x)
    rw [Map.linear_red]
    exact congrArg (red (M:=ordinary (D × P))) (Simplex.mask_mem hi x)
  · rw [Assembly.clip_apply,ite_eq_right hi]
    exact (congrArg (red (M:=ordinary (D × P))) (Simplex.mask_out hi x)).trans (red_base _ n)

def slots (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    Assembly.Slots I (ordinary (D × P)).A (family a D P).A where
  X := (family a D P).complex
  bottom z hz := d_bottom ((family a D P).grade_le 0 hz)
  mask := masks a D P
  d _ := (ordinary (D × P)).d
  eval := readSlots
  diff _ z _ := funext fun i => (evaluate a D P i).commute z
  restrict U _ _ hz := read_mask U hz
  raw n z hz := by
    refine ⟨fixedLabel D P,⟨n,Plot.constant⟩,encode z,fun i he => (read_encode z i).trans he,?_⟩
    rintro U ⟨i,_⟩ h
    apply encode_inj i
    rw [map_zero]
    exact (encode_mask U ((family a D P).grade_le _ hz)).trans h

def family_comparison (low : Lower a D P (n+1)) :
    (family a D P).complex.H (n+1) ≃+ (slots a D P).Q.H (n+1) :=
  (slots a D P).comparison _ (masks_detect low)

theorem family_lift_cycle {z : I → (ordinary (D × P)).A}
    (hz : z ∈ (slots a D P).Q.cycles n) :
    ∃ v ∈ (family a D P).complex.cycles n, readSlots v = z :=
  (slots a D P).lift_cycle n hz

end HaefligerThurston.Placement.Linear
