import PrefixGradedUniform
/-!
# A nominal-band approximant to every represented displacement

The approximating field is the ordinary time-degree truncation of the
Taylor displacement. The true map is never differentiated.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Graded
open Smooth Polynomial Finset Torus
open scoped Topology ContDiff
variable {P ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
  {s : Parameters P ι (n+2)} {U : V P ι} {J : P → Jet ι}

lemma displacement_coordinate (u : Vector s 1 U) (i : ι) :
    Within s (n+2) (fun p x => (omega (active s U p)-(id : Torus.Field ι)) x i)
      (fun p x => total (s.t p) (n+2) (unpack (n+2) (delta n U) p) x i) := by
  have hd := u.disp n
  have he := Within.poly (hd.short (n+1) i) (hd i) (trunc_close (n+1) (delta n U) i)
  have hw := (u.coordinate n i).trans
    ((Within.refl s (n+2) (fun _ x => x i)).add he.symm.scale)
  obtain ⟨A,hA,ha⟩ := hw
  refine ⟨A,hA,fun p x => ?_⟩
  dsimp only
  rw [Pi.sub_apply,PiLp.sub_apply,id_eq,total_unpack,active_component,sub_sub]
  exact ha p x

theorem displacement_approx (h : Inputs s J) :
    ∃ B, Cost s B ∧ ∀ p, ∃ F, Cube (nominal (s.H p) (n+2)) F ∧
      Near (s.t p^(n+2)*B p) (omega (total (s.t p) (n+2) (J p))-id) F := by
  have u := h.vector
  let V := delta n (inputs (n+2) J)
  let f := fun p => omega (active s (inputs (n+2) J) p)-id
  let g := fun p => total (s.t p) (n+2) (unpack (n+2) V p)
  obtain ⟨B,hB,hb⟩ := Within.vector (F:=f) (G:=g) (displacement_coordinate u)
  obtain ⟨A,hA,ha⟩ := (u.disp n).effective
  refine ⟨B,hB,fun p => ⟨g p,(ha p).cube (s.posH p).le,?_⟩⟩
  rw [←h.actuated p]
  exact hb p

theorem uniform_tail (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    ∃ b : ℕ, ∀ t H h R, Range t H h R → ∀ (J : Jet ι) (g : Torus.Field ι),
      Represents t H h R (n+2) J g →
      ∃ F, Cube (nominal H (n+2)) F ∧ Near (t^(n+2)*(R+R^b)) (g-id) F := by
  obtain ⟨B,hB,h⟩ := displacement_approx (Pair.first ι n)
  obtain ⟨b,hb⟩ := hB.bound
  refine ⟨b,fun t H h₀ R u J g hw => ?_⟩
  let p : Pair ι n := ⟨t,H,h₀,R,u,J,J,g,g,hw,hw⟩
  obtain ⟨F,hF,he⟩ := h p
  have h₀' : Near (t^(n+2)*R) (g-id) (omega (total t (n+2) J)-id) :=
    fun x => by rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_cancel_right];exact hw.close x
  refine ⟨F,hF,(h₀'.trans he).mono ?_⟩
  rw [mul_add]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (hb p) (pow_nonneg u.pos.le _)) _

end HaefligerThurston.Prefix.Graded
