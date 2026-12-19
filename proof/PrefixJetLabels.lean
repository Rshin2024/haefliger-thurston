import PrefixJetKernel
/-!
# Uniform control for independent frequency labels on the central layer

Splitting retains the original outlier bounds and produces coefficient
differences ≤tR. Independent assembly has no loss on coefficients and
only polynomial cost in returning to the supremum norm.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Graded.Stage.Last
open Smooth Finset Torus
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n N : ℕ} {t h R : ℝ}
    {x y : ↥(Last ι H n)}

def Label (N : ℕ) (t H h R : ℝ) (a : ℕ) (F G : Torus.Field ι) :=
  (∀ i, Witness.Cut t H h R N a (modes F i)) ∧
  (∀ i, Witness.Cut t H h R N a (modes G i)) ∧
  ∀ i k, ‖modes F i k - modes G i k‖ ≤ t*R

lemma top_bound (u : Bound N t h R x.val) (i : ι) :
    Witness.Cut t H.val h R N (n+1) (modes (x.val.jet (n+1)) i) :=
  u i (n+1) (mem_Ico.mpr (by omega))

lemma of_top (ht : 0≤t) (hr : 0≤R)
    (u : ∀ i, Witness.Cut t H.val h R N (n+1) (modes (x.val.jet (n+1)) i)) :
    Bound N t h R x.val := by
  intro i a _
  by_cases ha : a=n+1
  · rw [ha];exact u i
  refine ⟨fun k => ?_,fun k _ => ?_,fun k _ => ?_⟩ <;>
    simp only [table,off x a ha,modes_zero,norm_zero]
  · exact hr
  · positivity

lemma top_near (ht : 0<t) (u : PairBound N t h R x.val y.val) :
    Near (t*R) (x.val.jet (n+1)) (y.val.jet (n+1)) := by
  intro z
  have e := u.near z
  rw [field_eq,field_eq,Pi.smul_apply,Pi.smul_apply,←smul_sub,norm_smul,
    Real.norm_of_nonneg (pow_nonneg ht.le _),pow_succ t (n+1),mul_assoc] at e
  exact le_of_mul_le_mul_left e (pow_pos ht _)

lemma label (ht : 0<t) (u : PairBound N t h R x.val y.val) :
    Label N t H.val h R (n+1) (x.val.jet (n+1)) (y.val.jet (n+1)) := by
  refine ⟨top_bound u.left,top_bound u.right,fun i k => ?_⟩
  rw [←modes_sub (cube x).smooth.continuous (cube y).smooth.continuous]
  exact modes_bound (top_near ht u).small i k

lemma extract (ht : 0<t) (hr : 0≤R) (u : PairBound N t h R x.val y.val)
    (i : Frequencies.Index ι (topRadius H n)) :
    Label N t H.val h R (n+1) (((split ι H n x).toAdd i).val) (((split ι H n y).toAdd i).val) := by
  let F := x.val.jet (n+1)
  let G := y.val.jet (n+1)
  change Label _ _ _ _ _ _ (Frequencies.isolate i F) (Frequencies.isolate i G)
  obtain ⟨a,b,e⟩ := label ht u
  refine ⟨fun j => Frequencies.isolate_cut ht.le hr i j (a j),
    fun j => Frequencies.isolate_cut ht.le hr i j (b j),fun j k => ?_⟩
  rw [Frequencies.isolate_modes,Frequencies.isolate_modes]
  split
  · exact e j k
  · rw [sub_self,norm_zero];positivity

lemma recover (ht : 0<t) (hr : 0≤R)
    (u : Label N t H.val h R (n+1) (x.val.jet (n+1)) (y.val.jet (n+1))) :
    PairBound N t h (loss ι (topRadius H n)*R) x.val y.val := by
  have hl := topRadius_one H n
  have hk := (basic ι (zero_le_one.trans hl)).1
  have hR := le_mul_of_one_le_left hr hk
  refine ⟨(of_top (x:=x) ht.le hr u.1).enlarge ht.le hR,
    (of_top (x:=y) ht.le hr u.2.1).enlarge ht.le hR,fun z => ?_⟩
  have e := ((cube x).sub (cube y)).low hl (mul_nonneg ht.le hr)
    (fun i k => by
      rw [modes_sub (cube x).smooth.continuous (cube y).smooth.continuous]
      exact u.2.2 i k)
  rw [field_eq,field_eq,Pi.smul_apply,Pi.smul_apply,←smul_sub,norm_smul,
    Real.norm_of_nonneg (pow_nonneg ht.le _)]
  exact (mul_le_mul_of_nonneg_left (e z) (pow_nonneg ht.le (n+1))).trans_eq
    (by rw [pow_succ t (n+1)];ring)

lemma independent (ht : 0<t) (hr : 0≤R) (f g : Frequencies.Family ι (topRadius H n))
    (u : ∀ i, Label N t H.val h R (n+1) (f i).val (g i).val) :
    Label N t H.val h R (n+1) (Frequencies.collect f) (Frequencies.collect g) := by
  have hl := zero_le_one.trans (topRadius_one H n)
  refine ⟨Frequencies.independent hl ht.le hr f (fun i => (u i).1),
    Frequencies.independent hl ht.le hr g (fun i => (u i).2.1),fun j k => ?_⟩
  by_cases h : k ∈ Phase.box ι (topRadius H n)
  · let i := Frequencies.locator (topRadius H n) k h
    have e : k ∈ i.val := (Frequencies.orbit_iff i k).mpr rfl
    rw [Frequencies.collect_modes f i _ _ e,Frequencies.collect_modes g i _ _ e]
    exact (u i).2.2 j k
  · have e := lt_of_not_ge (mt (box_iff hl).mpr h)
    rw [(Frequencies.collect_cube f).vanish j k e,(Frequencies.collect_cube g).vanish j k e,
      sub_self,norm_zero]
    positivity

lemma split_back (f : Frequencies.Family ι (topRadius H n)) :
    ((split ι H n).symm (Multiplicative.ofAdd f)).val.jet (n+1) = Frequencies.collect f :=
  put_field H n ⟨_,Frequencies.collect_cube f⟩

theorem assemble (ht : 0<t) (hr : 0≤R) (f g : Frequencies.Family ι (topRadius H n))
    (u : ∀ i, Label N t H.val h R (n+1) (f i).val (g i).val) :
    PairBound N t h (loss ι (topRadius H n)*R)
      ((split ι H n).symm (Multiplicative.ofAdd f)).val
      ((split ι H n).symm (Multiplicative.ofAdd g)).val := by
  apply recover ht hr
  rw [split_back,split_back]
  exact independent ht hr f g u

end HaefligerThurston.Prefix.Graded.Stage.Last
