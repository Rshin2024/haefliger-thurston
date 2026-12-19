import HigherRealTorusChange

/-! Actual products of periodic lifts and the congruence for their
normalized logarithms, in the periodic-input uniform ring. -/

noncomputable section
namespace HaefligerThurston.TorusCalc
open Smooth Evaluation
variable {ι J : Type} [Fintype ι] [DecidableEq ι] {D n : ℕ} {ts : Hopf.Terms}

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

lemma coordinates (n : ℕ) : Close (time ι J ^ D) (n+2) Φ.coords
    (translate D (disp (chart ι J) (time ι J ^ D) n Φ.X)) := by
  intro i
  have h := Φ.expansion (n+2) ((chart ι J).coord i)
  rw [coordinate] at h
  exact h

lemma coordinate_value (p : Data ι J) (x : Space ι) :
    (change Φ.coords p).fn x = (Φ.path p).map 1 x := by
  ext i; rw [← Map.value_coord, change_coord]; rfl

lemma pull_formula (f : R ι J) (hf : IsPer f) :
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

def face (D : ℕ) (U V : Vec ι J) (hu : ∀ i, IsPer (U i)) : Vec ι J :=
  fun i => V i + applyMap (translate D V) (U i) (hu i)

lemma face_value (D : ℕ) (U V : Vec ι J) (hu : ∀ i, IsPer (U i))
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

theorem actual_face (Φ Ψ : Motion ι J D) {U V : Vec ι J} (hu : ∀ i, IsPer (U i))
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

def normalize (D n : ℕ) (V : Vec ι J) :=
  log (chart ι J) (time ι J^D) n V n

theorem actual_bch (hb : BCH n ts) (Φ Ψ : Motion ι J D) (f : R ι J) :
    Cong (time ι J^D) n (Ψ.hom (Φ.hom f))
      (taylor (chart ι J) (time ι J^D) n
        (merge (chart ι J) (time ι J^D) ts Φ.X Ψ.X) f) :=
  (Ψ.preserves (Φ.expansion n f)).trans
    ((Ψ.expansion n _).trans (bch_polynomial hb ((time_flat ι J).pow D) Φ.X Ψ.X f))

/-- The logarithm is evaluated on the actual product, whose normalized
displacement was computed by face_value. It agrees after substitution at
every derivative order, with uniform error bounded by time^(D*n). -/
theorem normalized_face (hb : BCH (n+2) ts) (Φ Ψ : Motion ι J D)
    {U V : Vec ι J} (hu : ∀ i, IsPer (U i))
    (h : Φ.X = normalize D n U) (k : Ψ.X = normalize D n V) :
    Close (time ι J ^ D) n (normalize D n (face D U V hu))
      (merge (chart ι J) (time ι J^D) ts (normalize D n U) (normalize D n V)) := by
  have h1 := actual_face (n:=n) Φ Ψ hu (Φ.inverse_input U h) (Ψ.inverse_input V k)
  rw [←h, ←k]
  apply log_unique ((time_flat ι J).pow D)
  intro i
  have h2 := actual_bch hb Φ Ψ ((chart ι J).coord i)
  rw [coordinate] at h2
  have h3 := (h2.symm.weaken (Nat.le_succ (n+1))).trans (h1 i)
  exact Cong.cancel ((time_regular ι J).pow D) (Cong.uncenter h3)

end HaefligerThurston.TorusCalc
