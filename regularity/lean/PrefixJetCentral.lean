import PrefixJetGroup
/-!
# Centrality and the exact additive law on the final layer

A top-layer generator acts by an operator annihilating every positive
generator on either side. Hence BCH multiplication by a top element is
exactly ordinary addition, including its effect on all lower grades.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Graded
open Smooth Polynomial Finset Torus IsNilpotent
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n N : ℕ}
    {H : ℝ} {J K : Jet ι}

omit [DecidableEq ι] in
lemma cube_add {F G : Torus.Field ι} (u : Cube H F) (v : Cube H G) : Cube H (F+G) := by
  refine ⟨⟨u.smooth.add v.smooth,fun q x => congrArg₂ (· + ·) (u.per q x) (v.per q x)⟩,?_⟩
  intro i k hk
  rw [modes_add u.smooth.continuous v.smooth.continuous,u.vanish i k hk,v.vanish i k hk,add_zero]

omit [DecidableEq ι] in
lemma Nominal.add (u : Nominal H N J) (v : Nominal H N K) : Nominal H N (J+K) :=
  ⟨fun a ha => cube_add (u.layer a ha) (v.layer a ha),
    fun a ha => by rw [Pi.add_apply,u.outside a ha,v.outside a ha,add_zero]⟩

lemma operator_add (u : Nominal H (n+2) J) (v : Nominal H (n+2) K) :
    operator n (model (n+2) (J+K)) = operator n (model (n+2) J) + operator n (model (n+2) K) := by
  have e : operator n (model (n+2) (J+K)) = operator n (model (n+2) J + model (n+2) K) := by
    apply operator_eq
    intro i j hj
    rw [Pi.add_apply,coeff_add,model_coeff _ _ _ hj,model_coeff _ _ _ hj,model_coeff _ _ _ hj]
    apply Subtype.ext;funext x
    change value x (component ((J+K) (j+1)) i) =
      value x (component (J (j+1)) i + component (K (j+1)) i)
    rw [component_apply ((u.add v).regular _),map_add,
      component_apply (u.regular _),component_apply (v.regular _)]
    rfl
  exact e.trans (Evaluation.scaled_add _ _ _ _)

def Top (n : ℕ) (J : Jet ι) : Prop := ∀ a ∈ Ico 1 (n+1), J a = 0

lemma top_factor (h : Top n J) : ∃ U : TimeField ι, model (n+2) J = (X : (Fun ι)[X])^n • U := by
  refine Evaluation.factor ((X : (Fun ι)[X])^n) (P:=model (n+2) J) ?_
  intro i;rw [X_pow_dvd_iff];intro j hj
  rw [model_coeff _ _ _ (by omega),h (j+1) (mem_Ico.mpr (by omega))]
  apply Subtype.ext;funext x
  exact component_apply (Regular.zero ι) i x

lemma annihilates {A : Type} [CommRing A] [Algebra ℚ A]
    {D : HaefligerThurston.Chart ι A} {z : A} (hz : Evaluation.Flat D z)
    (U V : ι → A) (n : ℕ) :
    Commute (Evaluation.scaled hz (n+2) (z^n • U)) (Evaluation.scaled hz (n+2) V) := by
  change Evaluation.scaled _ _ _ * Evaluation.scaled _ _ _ =
    Evaluation.scaled _ _ _ * Evaluation.scaled _ _ _
  apply LinearMap.ext;intro x
  obtain ⟨f,rfl⟩ := (Evaluation.divisible z (n+2)).mkQ_surjective x
  rw [Module.End.mul_apply,Module.End.mul_apply]
  simp only [Evaluation.scaled_apply,act_mulfield,Evaluation.act_const hz,
    Evaluation.act_const (hz.pow n),Evaluation.proj_eq]
  exact ⟨act D U (act D V f) - act D V (act D U f),by ring⟩

lemma top_commute (h : Top n J) (V : TimeField ι) :
    Commute (operator n (model (n+2) J)) (operator n V) := by
  obtain ⟨U,e⟩ := top_factor h
  rw [e]
  exact annihilates (flatTime ι) U V n

lemma neg_nil (n : ℕ) (U : TimeField ι) : IsNilpotent (-operator n U) := by
  refine ⟨n+2,?_⟩
  rw [←neg_one_smul ℚ (operator n U),smul_pow,operator,Evaluation.scaled_nil,smul_zero]

theorem top_product (hH : 1≤H) (u : Nominal H (n+2) J) (v : Nominal H (n+2) K)
    (h : Top n J) : bch n J K = J+K ∧ bch n K J = J+K := by
  let A := operator n (model (n+2) J)
  let B := operator n (model (n+2) K)
  have he : Commute (-A) (-B) :=
    (top_commute h (model (n+2) K)).neg_left.neg_right
  have eq : code n (J+K) = code n J * code n K := by
    rw [code,operator_add u v,neg_add]
    exact exp_add_of_commute he (neg_nil n _) (neg_nil n _)
  have eq' : code n (J+K) = code n K * code n J := by
    rw [code,operator_add u v,neg_add,add_comm (-operator n (model (n+2) J))]
    exact exp_add_of_commute he.symm (neg_nil n _) (neg_nil n _)
  exact ⟨code_injective (Nominal.mul hH u v) (u.add v) ((code_product le_rfl hH u v).trans eq'.symm),
    code_injective (Nominal.mul hH v u) (u.add v) ((code_product le_rfl hH v u).trans eq.symm)⟩

namespace Stage
variable {D : Radius}

lemma ker_top (x : Stage ι D (n+1)) :
    lower D ι (Nat.le_succ n) x = 1 ↔ Top (n+1) x.jet := by
  constructor
  · intro h a ha
    rw [←lower_in (Nat.le_succ n) _ _ ha,h,one_jet,Pi.zero_apply]
  · intro h
    apply detect;apply code_equal
    intro a ha
    rw [lower_in _ _ _ ha,h _ ha,one_jet,Pi.zero_apply]

theorem central (x : Stage ι D (n+1)) (hx : lower D ι (Nat.le_succ n) x = 1)
    (y : Stage ι D (n+1)) : x*y = y*x ∧ (x*y).jet = x.jet+y.jet := by
  obtain ⟨a,b⟩ := top_product D.property x.valid y.valid ((ker_top x).mp hx)
  exact ⟨ext (a.trans b.symm),a⟩

end Stage
end HaefligerThurston.Prefix.Graded
