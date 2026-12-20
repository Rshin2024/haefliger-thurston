import FiniteDirect.Order
import FiniteDirect.PlaqueDyadic
import FiniteDirect.PlaqueRegular
import FiniteDirect.PlaqueUniform

/-!
# Global transport determined by plaque germs

Local triangle laws on a compact simplex have a uniform positive
radius. Each bisection doubles this radius without changing the germ.
Once the radius exceeds one, the law holds on the whole simplex.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Plaque
open Filter
open scoped Topology ContDiff
variable {k n : ℕ} {T U : Data n k} {r : ℝ}

omit [FiniteDirect.Regularity] in
lemma Agree.refl (T : Data n k) : Agree T T :=
  fun _ _ => Eventually.of_forall fun _ => rfl

omit [FiniteDirect.Regularity] in
lemma Agree.symm (h : Agree T U) : Agree U T :=
  fun a x => (h a x).mono fun _ e => e.symm

omit [FiniteDirect.Regularity] in
lemma Agree.trans {V : Data n k} (h : Agree T U) (w : Agree U V) : Agree T V :=
  fun a x => ((h a x).and (w a x)).mono fun _ e => e.1.trans e.2

lemma iteration (ht : Local T) (hr : 0 < r) (h : Triangle T r)
    (w : Spatial T r) (d : ℕ) :
    ∃ V : Data n k, Agree T V ∧ Supported V ∧ (∀ a x, V a a x = x) ∧
      Triangle V (2^d*r) ∧ Spatial V (2^d*r) := by
  induction d with
  | zero =>
    simp only [pow_zero,one_mul]
    exact ⟨T,.refl _,ht.support,ht.identity,h,w⟩
  | succ d ih =>
    obtain ⟨V,e,s,i,t,m⟩ := ih
    rw [pow_succ',mul_assoc]
    have eq : Agree V (step V) := near_agree (by positivity) t.same
    exact ⟨step V,e.trans eq,s.step,step_identity i,t.double,m.double⟩

lemma extend (h : Local T) : ∃ V : Data n k, Valid V ∧ Agree T V := by
  obtain ⟨r,hr,h₁,h₂⟩ := local_uniform h
  obtain ⟨d,hd⟩ := expands hr
  obtain ⟨V,e,s,i,t,m⟩ := iteration h hr h₁ h₂ d
  have q (a b : Δ k) : dist a b < 2^d*r := (small a b).trans_lt hd
  exact ⟨V,valid_of_diagonal i (fun a b c => t a b c (q _ _) (q _ _) (q _ _)) s
    (fun a x => regular_agree e a x (h.smooth a x)) (fun a b => m a b (q _ _)),e⟩

lemma fixed (h : Valid T) : step T = T :=
  funext fun a => funext fun b => funext fun x => h.composition a _ b x

lemma unique (h : Valid T) (w : Valid U) (e : Agree T U) : T = U := by
  obtain ⟨r,hr,s⟩ := agree_uniform h.support w.support e
  have all (d : ℕ) : Near T U (2^d*r) := by
    induction d with
    | zero => simpa only [pow_zero,one_mul] using s
    | succ d ih => simpa only [pow_succ',mul_assoc,fixed h,fixed w] using ih.double
  obtain ⟨d,hd⟩ := expands hr
  exact funext fun a => funext fun b => all d a b ((small a b).trans_lt hd)

theorem unique_extension (h : Local T) :
    ∃! V : Data n k, Valid V ∧ Agree T V := by
  obtain ⟨V,hv,e⟩ := extend h
  exact ⟨V,⟨hv,e⟩,fun _ w => unique w.1 hv (w.2.symm.trans e)⟩

end FiniteTransport.Plaque
