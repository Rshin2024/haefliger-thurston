import EvaluationBCH
/-!
# Logarithm of an actual face

The single algebraic input is the ordinary associative BCH identity
for the chosen finite Lie polynomial. The proof uses the action on
the uniform ring modulo zⁿ, then cancels exactly one z. No division
by a cutoff occurs.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Hopf

variable {ι J : Type} [Fintype ι] [DecidableEq ι] {D n : ℕ} {ts : Terms}

lemma BCH.down {m : ℕ} (h : BCH n ts) (he : m ≤ n) : BCH m ts :=
  fun A _ _ x y hv => h A x y (fun l hl => hv l (he.trans hl))

def normalize (D n : ℕ) (V : Vec ι J) :=
  log (chart ι J) (time ι J^D) n V n

lemma normalize_support (D n : ℕ) {V : Vec ι J} {s : ℝ}
    (h : ∀ i, V i ∈ region ι J s) : ∀ i, normalize D n V i ∈ region ι J s :=
  log_mem (A:=R ι J) (V:=V) (I:=region ι J s) h (chart ι J) (time ι J ^ D) n n

lemma face_support (D : ℕ) (U V : Vec ι J) (hu : ∀ i, U i ∈ region ι J 1) {s : ℝ}
    (h : ∀ i, U i ∈ region ι J s) (k : ∀ i, V i ∈ region ι J s) :
    ∀ i, face D U V hu i ∈ region ι J s := by
  intro i p x hx
  have e : (change (translate D V) p).fn x = x := by
    rw [translate_value, vector]
    have hz (j : ι) : Smooth.value x (((atData p).hom ∘ V) j) = 0 := k j p x hx
    simp only [hz,zero_smul,Finset.sum_const_zero,smul_zero,add_zero]
  change Smooth.value x ((V i).val p) + Smooth.value ((change (translate D V) p).fn x)
    ((U i).val p) = 0
  rw [e]
  exact (congrArg₂ (· + ·) (k i p x hx) (h i p x hx)).trans (zero_add _)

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
    {U V : Vec ι J} (hu : ∀ i, U i ∈ region ι J 1)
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

set_option maxHeartbeats 800000 in
theorem normalized_substitution (hb : BCH (n+2) ts) (Φ Ψ : Motion ι J D)
    {U V : Vec ι J} (hu : ∀ i, U i ∈ region ι J 1)
    (h : Φ.X = normalize D n U) (k : Ψ.X = normalize D n V)
    (f : MvPolynomial (Jets.Variables ι ι) (Width.Ring ι)) :
    Cong (time ι J) (D*n)
      ((substitute (fromWidth ι J) (normalize D n (face D U V hu))).hom f)
      ((substitute (fromWidth ι J)
        (merge (chart ι J) (time ι J^D) ts (normalize D n U) (normalize D n V))).hom f) :=
  by
    have e := normalized_face hb Φ Ψ hu h k
    exact Cong.power (D:=D) (n:=n) (eval_close (fromWidth ι J) ((time_flat ι J).pow D) e f)

end HaefligerThurston.Evaluation
