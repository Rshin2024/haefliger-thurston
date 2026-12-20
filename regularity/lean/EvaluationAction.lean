import EvaluationChange
/-!
# Pullbacks, the negative-flow sign, and actual product displacement
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Smooth
variable {ι J : Type} [Fintype ι] [DecidableEq ι] {D n : ℕ}

section generic
variable {A : Type} [CommRing A] {x y z : A}

lemma Cong.power (h : Cong (z^D) n x y) : Cong z (D*n) x y := by
  unfold Cong at *; rwa [pow_mul]

lemma Cong.of_power (h : Cong z (D*n) x y) : Cong (z^D) n x y := by
  unfold Cong at *; rwa [←pow_mul]

lemma Cong.cancel (hz : IsLeftRegular z) (h : Cong z (n+1) (z*x) (z*y)) :
    Cong z n x y := by
  obtain ⟨w,hw⟩ := h
  rw [←mul_sub, pow_succ', mul_assoc] at hw
  exact ⟨w, hz hw⟩

lemma Cong.uncenter {a : A} (h : Cong z n (a+x) (a+y)) : Cong z n x y := by
  unfold Cong at *
  rwa [add_sub_add_left_eq_sub] at h

lemma Cong.map {B : Type} [CommRing B] (h : Cong z n x y) (φ : A →+* B) :
    Cong (φ z) n (φ x) (φ y) := by
  obtain ⟨w,hw⟩ := h
  exact ⟨φ w, by rw [←map_sub, hw, map_mul, map_pow]⟩

end generic

def translate (D : ℕ) (U : Vec ι J) : Vec ι J := fun i => (chart ι J).coord i + time ι J ^ D * U i

lemma translate_value (D : ℕ) (U : Vec ι J) (p : Data ι J) (x : Space ι) :
    (change (translate D U) p).fn x =
      x + (p.t.val^D) • vector ((atData p).hom ∘ U) x := by
  ext i
  rw [← Map.value_coord, change_coord, translate, PiLp.add_apply, PiLp.smul_apply, vector_value]
  change value x ((atData p).hom ((chart ι J).coord i + time ι J^D * U i)) = _
  rw [RingHom.map_add, (atData p).coord, RingHom.map_mul, RingHom.map_pow, map_add, map_mul, map_pow]
  rfl

namespace Motion
variable (Φ : Motion ι J D)

def hom : R ι J →+* R ι J where
  toFun := Φ.pull
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_one' := rfl
  map_zero' := rfl

def coords : Vec ι J := Φ.hom ∘ (chart ι J).coord

lemma pull_time : Φ.hom (time ι J) = time ι J := rfl

lemma preserves {x y : R ι J} (h : Cong (time ι J ^ D) n x y) :
    Cong (time ι J ^ D) n (Φ.hom x) (Φ.hom y) := by
  have e := h.map (B:=R ι J) Φ.hom
  rwa [RingHom.map_pow, pull_time] at e

lemma coordinates (n : ℕ) : Close (time ι J ^ D) (n+2) Φ.coords
    (translate D (disp (chart ι J) (time ι J ^ D) n Φ.X)) := by
  intro i
  have h := Φ.expansion (n+2) ((chart ι J).coord i)
  rw [coordinate] at h
  exact h

lemma coordinate_value (p : Data ι J) (x : Space ι) :
    (change Φ.coords p).fn x = (Φ.path p).map 1 x := by
  ext i; rw [← Map.value_coord, change_coord]; rfl

lemma pull_formula (f : R ι J) (hf : f ∈ region ι J 1) :
    Φ.hom f = applyMap Φ.coords f hf := by
  apply Subtype.ext; funext p
  apply Subtype.ext; funext x
  exact congrArg (f.val p).val (Φ.coordinate_value p x).symm

theorem inverse_input (V : Vec ι J)
    (hv : Φ.X = log (chart ι J) (time ι J ^ D) n V n) :
    Close (time ι J ^ D) (n+1) Φ.coords (translate D V) := by
  intro i
  have h := (Φ.coordinates n i).weaken (Nat.le_succ (n+1))
  rw [hv] at h
  exact h.trans ((Cong.refl _ _ _).add (disp_log ((time_flat ι J).pow D) n n V i).gain)

end Motion

def face (D : ℕ) (U V : Vec ι J) (hu : ∀ i, U i ∈ region ι J 1) : Vec ι J :=
  fun i => V i + applyMap (translate D V) (U i) (hu i)

lemma face_value (D : ℕ) (U V : Vec ι J) (hu : ∀ i, U i ∈ region ι J 1)
    (p : Data ι J) (x : Space ι) :
    (change (translate D (face D U V hu)) p).fn x =
      (change (translate D U) p).fn ((change (translate D V) p).fn x) := by
  ext i
  rw [translate_value, translate_value, PiLp.add_apply, PiLp.smul_apply, vector_value,
    PiLp.add_apply, PiLp.smul_apply, vector_value, Function.comp_apply, face, RingHom.map_add, map_add]
  have e : value x ((atData p).hom (applyMap (translate D V) (U i) (hu i))) =
    value ((change (translate D V) p).fn x) (((atData p).hom ∘ U) i) := rfl
  rw [e, smul_add, ←add_assoc, translate_value D V, PiLp.add_apply, PiLp.smul_apply, vector_value]
  rfl

theorem actual_face (Φ Ψ : Motion ι J D) {U V : Vec ι J} (hu : ∀ i, U i ∈ region ι J 1)
    (h : Close (time ι J ^ D) (n+1) Φ.coords (translate D U))
    (k : Close (time ι J ^ D) (n+1) Ψ.coords (translate D V)) :
    Close (time ι J ^ D) (n+1) (Ψ.hom ∘ Φ.coords) (translate D (face D U V hu)) := by
  intro i
  have ho := Ψ.preserves (h i)
  rw [translate, RingHom.map_add, RingHom.map_mul, RingHom.map_pow, Ψ.pull_time, Ψ.pull_formula _ (hu i)] at ho
  have hi : Cong (time ι J ^ D) n (applyMap Ψ.coords (U i) (hu i))
      (applyMap (translate D V) (U i) (hu i)) :=
    Cong.of_power (apply_close (fun j => ((k j).weaken (Nat.le_succ n)).power) (hu i))
  rw [Function.comp_apply, translate, face, mul_add, ← add_assoc]
  exact ho.trans ((k i).add hi.gain)

end HaefligerThurston.Evaluation
