import PlaceModels

/-!
# Binary detection for the actual smooth array simplicial set

The two input arrays need not already be supported in their respective
parts. Splicing them is a natural operation on all simultaneous arrays.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear
open Model ThinArray AffinePlot Refinement

lemma MapEq {M N : Model} {f g : Model.Map M N}
    (h : ∀ n (x : M.obj n), f.f x = g.f x) : f = g := by
  cases f
  cases g
  congr
  funext n x
  exact h n x

def identity (M : Model) : Model.Map M M where
  f x := x
  based _ := rfl
  pull _ _ := rfl

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {a : Weight I} {n m : ℕ}

lemma combine_pull (U : Set I) (x y : Simplex a D P n) (v : Fin (m+1) → Point n) :
    (Simplex.combine U x y).pull v = Simplex.combine U (x.pull v) (y.pull v) := by
  apply Simplex.ext
  intro i
  change ((Simplex.combine U x y).val i).pull v = _
  by_cases hi : i ∈ U
  · rw [Simplex.combine_mem hi,Simplex.combine_mem hi];rfl
  · rw [Simplex.combine_out hi,Simplex.combine_out hi];rfl

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] in
lemma combine_self (U : Set I) (x : Simplex a D P n) : Simplex.combine U x x = x := by
  apply Simplex.ext
  intro i
  by_cases hi : i ∈ U
  · exact Simplex.combine_mem hi _ _
  · exact Simplex.combine_out hi _ _

def binary (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (U : Set I) : Binary (family a D P) (family a D P) (family a D P) where
  mix := {
    pair x y := Simplex.combine U x y
    based _ := combine_self _ _
    natural x y _ := combine_pull _ x y _ }
  first := identity _
  second := identity _
  reconstruct _ := combine_self _ _

lemma binary_left (U : Set I) : (binary a D P U).left = mask a D P U := by
  apply MapEq
  intro n x
  rfl

lemma binary_right (U : Set I) : (binary a D P U).right = mask a D P Uᶜ := by
  apply MapEq
  intro n x
  change Simplex.combine U Simplex.base x = Simplex.mask Uᶜ x
  apply Simplex.ext
  intro i
  by_cases hi : i ∈ U
  · rw [Simplex.combine_mem hi,Simplex.mask_out (show i ∉ Uᶜ from fun h => h hi)]
    rfl
  · rw [Simplex.combine_out hi,Simplex.mask_mem (show i ∈ Uᶜ from hi)]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] in
lemma masks_meet (S T : Set I) (σ : Simplex a D P n) :
    Simplex.mask S (Simplex.mask T σ) = Simplex.mask (S ∩ T) σ := by
  apply Simplex.ext
  intro i
  by_cases hs : i ∈ S
  · rw [Simplex.mask_mem hs]
    by_cases ht : i ∈ T
    · rw [Simplex.mask_mem ht,Simplex.mask_mem (Set.mem_inter hs ht)]
    · rw [Simplex.mask_out ht,Simplex.mask_out (show i ∉ S ∩ T from fun h => ht h.2)]
  · rw [Simplex.mask_out hs,Simplex.mask_out (show i ∉ S ∩ T from fun h => hs h.1)]

def masks (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    Assembly.Masks (family a D P).complex I where
  cut U := (mask a D P U).chain
  empty n z hz := by
    apply AddMonoidHom.mem_ker.mp
    apply (AddSubgroup.closure_le _).mpr _ hz
    rintro _ ⟨x,rfl⟩
    apply AddMonoidHom.mem_ker.mpr
    rw [Map.chain_red,show (mask a D P ∅).f x = (family a D P).base n from mask_empty x,red_base]
  full n z _ := by
    apply on_gen (g:=AddMonoidHom.id _)
    intro n x
    change (mask a D P Set.univ).linear (gen x) = gen x
    rw [Map.linear_gen,show (mask a D P Set.univ).f x = x from mask_all x]
  meet S T n z _ := by
    apply on_gen (f:=(mask a D P S).linear.comp (mask a D P T).linear)
    intro n x
    change (mask a D P S).linear ((mask a D P T).linear (gen x)) =
      (mask a D P (S ∩ T)).linear (gen x)
    rw [Map.linear_gen,Map.linear_gen,Map.linear_gen]
    exact congrArg (Model.gen (M:=family a D P)) (masks_meet S T x)

theorem masks_detect (low : Lower a D P (n+1)) : (masks a D P).Detect (n+1) :=
  Binary.detect _ (binary a D P) (family_lower low)
    (fun S => congrArg Model.Map.chain (binary_left S))
    (fun S => congrArg Model.Map.chain (binary_right S))

end HaefligerThurston.Placement.Linear
