import EvaluationPack
/-!
# The cutoff bracket and normalized substitution

Multiplication by the cutoff intertwines the two brackets, with no
regularity or cancellation assumption on the cutoff. On fields in the
inner support ideal the cutoff bracket is the ordinary bracket.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Hopf Jets
variable {ι A B : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [CommRing B]
  [Algebra ℚ A] [Algebra ℚ B] {D : Chart ι A} {E : Chart ι B} {z : A}

def twist (D : Chart ι A) (c : A) (P Q : ι → A) :=
  c • vfBracket D P Q + act D P c • Q - act D Q c • P

lemma twist_intertwines (D : Chart ι A) (c : A) (P Q : ι → A) :
    c • twist D c P Q = vfBracket D (c • P) (c • Q) := by
  funext i
  simp only [twist, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, vfBracket,
    act_mulfield,act_mul]
  ring

lemma DiffMap.twist_map (φ : DiffMap D E) (c : A) (P Q : ι → A) :
    φ.hom ∘ twist D c P Q = twist E (φ.hom c) (φ.hom ∘ P) (φ.hom ∘ Q) := by
  funext i
  simp only [twist,Function.comp_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    map_sub,map_add,map_mul,φ.action,vfBracket]

lemma twist_support {I K : Ideal A} (p : Plateau I K) (h : Stable D I)
    {P Q : ι → A} (hP : ∀ i, P i ∈ I) (hQ : ∀ i, Q i ∈ I) :
    twist D p.u P Q = vfBracket D P Q := by
  have ha : act D P p.u = 0 := Finset.sum_eq_zero (fun i _ => p.deriv h (hP i) i)
  have hb : act D Q p.u = 0 := Finset.sum_eq_zero (fun i _ => p.deriv h (hQ i) i)
  have he : vfBracket D P Q ∈ fields ι I := (field_region h).mixed _ _ hQ
  rw [twist,ha,hb,zero_smul,zero_smul,add_zero,sub_zero]
  funext j
  exact p.inner _ (he j)

def branch (D : Chart ι A) (z c : A) (U V : ι → A) : Term → ι → A
  | .first => U
  | .second => V
  | .bracket a b => z • twist D c (branch D z c U V a) (branch D z c U V b)

def correction (D : Chart ι A) (z c : A) (U V : ι → A) : Terms → ι → A
  | [] => 0
  | (q,a,b)::l => q • branch D z c U V (.bracket a b) + correction D z c U V l

def insert (D : Chart ι A) (z c : A) (ts : Terms) (U V : ι → A) :=
  U + V + correction D z c U V ts

lemma branch_scale (hz : Flat D z) (c : A) (U V : ι → A) (t : Term) :
    z • (c • branch D z c U V t) =
      tree D 1 (z • (c • U)) (z • (c • V)) t := by
  induction t with
  | first | second => rfl
  | bracket a b ha hb =>
    rw [branch,tree,one_smul,←ha,←hb,scale_pair hz hz,← twist_intertwines,smul_comm c z,
      smul_smul]

theorem insert_scale (hz : Flat D z) (c : A) (ts : Terms) (U V : ι → A) :
    z • (c • insert D z c ts U V) = merge D 1 ts (z • (c • U)) (z • (c • V)) := by
  simp only [insert,merge,smul_add]
  congr 1
  induction ts with
  | nil => simp [correction,extra]
  | cons t ts ih =>
    obtain ⟨q,a,b⟩ := t
    rw [correction,extra,smul_add,smul_add,ih,smul_comm c q,smul_comm z q,branch_scale hz]

lemma DiffMap.branch_map (φ : DiffMap D E) (z c : A) (U V : ι → A) (t : Term) :
    φ.hom ∘ branch D z c U V t =
      branch E (φ.hom z) (φ.hom c) (φ.hom ∘ U) (φ.hom ∘ V) t := by
  induction t with
  | first | second => rfl
  | bracket a b ha hb =>
    rw [branch,branch,←ha,←hb,←φ.twist_map]
    funext i
    simp only [Function.comp_apply, Pi.smul_apply,smul_eq_mul,map_mul]

theorem DiffMap.insert_map (φ : DiffMap D E) (z c : A) (ts : Terms) (U V : ι → A) :
    φ.hom ∘ insert D z c ts U V =
      insert E (φ.hom z) (φ.hom c) ts (φ.hom ∘ U) (φ.hom ∘ V) := by
  have h : φ.hom ∘ correction D z c U V ts =
      correction E (φ.hom z) (φ.hom c) (φ.hom ∘ U) (φ.hom ∘ V) ts := by
    induction ts with
    | nil => funext i;exact map_zero _
    | cons t ts ih =>
      obtain ⟨q,a,b⟩ := t
      rw [correction,correction,←ih,←φ.branch_map]
      funext i
      simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,map_add,φ.smul]
  rw [insert,insert,←h]
  funext i
  simp only [Function.comp_apply,Pi.add_apply,map_add]

lemma branch_inner {I K : Ideal A} (p : Plateau I K) (h : Stable D I) (z : A)
    {U V : ι → A} (hu : ∀ i, U i ∈ I) (hv : ∀ i, V i ∈ I) (t : Term) :
    (∀ i, branch D z p.u U V t i ∈ I) ∧ branch D z p.u U V t = tree D z U V t := by
  induction t with
  | first => exact ⟨hu,rfl⟩
  | second => exact ⟨hv,rfl⟩
  | bracket a b ha hb =>
    rw [branch,tree,twist_support p h ha.1 hb.1]
    refine ⟨fun i => I.mul_mem_left _ ((field_region h).mixed _ _ hb.1 i), ?_⟩
    rw [ha.2,hb.2]

theorem insert_inner {I K : Ideal A} (p : Plateau I K) (h : Stable D I) (z : A)
    {U V : ι → A} (hu : ∀ i, U i ∈ I) (hv : ∀ i, V i ∈ I) (ts : Terms) :
    insert D z p.u ts U V = merge D z ts U V := by
  rw [insert,merge]
  congr 1
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨q,a,b⟩ := t
    rw [correction,extra,ih,(branch_inner p h z hu hv (.bracket a b)).2]

end HaefligerThurston.Evaluation
