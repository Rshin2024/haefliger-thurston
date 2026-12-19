import TailPartial

/-!
# Transferring fiber operators by Alexander–Whitney and shuffle

Use the same fiber operator for every base projection. This works for
arbitrary maps on base groups, including maps killing nontrivial steps.
-/

namespace HaefligerThurston.Tail.AW

open Refinement Refinement.Tuples Bar

noncomputable section

variable {K Q R : Type} [Group K] [Group Q] [Group R]

def test (H : Bar K →+ Bar K) (us : List K) (vs : List Q) : Bar (K × Q) :=
  cross (H (gen us)) (gen vs)

lemma test_deg (H : Bar K →+ Bar K) {ts : List (K × Q)} (h : Degenerate ts) :
    cuts (test H) ts = 0 := by
  apply cuts_zero
  intro us vs c
  rcases c.degenerate h with e|e <;> simp [test,gen_degenerate e]

lemma test_translate (H : Bar K →+ Bar K) (ts : List (K × Q)) (a : K × Q) :
    cuts (test H) (ts.map (fun p => p*a)) = cuts (test H) ts := by
  have e : (fun p : K × Q => p*a) = Prod.map (fun x => x*a.1) (fun y => y*a.2) := rfl
  rw [e,cuts_reindex]
  exact cuts_congr (fun _ _ _ => by simp [test])

def transfer (Q : Type) [Group Q] (H : Bar K →+ Bar K) : Bar (K × Q) →+ Bar (K × Q) :=
  lift (cuts (test H)) rfl (fun _ h => test_deg _ h) (test_translate _)

lemma transfer_gen (H : Bar K →+ Bar K) (ts : List (K × Q)) :
    transfer Q H (gen ts) = cuts (test H) ts := lift_gen _ _ _ _ _

lemma transfer_raw (H : Bar K →+ Bar K) (z : Raw (K × Q)) :
    transfer Q H (raw _ z) = evalList (cuts (test H)) z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of ts =>
    change transfer Q H (gen ts) = evalList _ (word ts)
    rw [transfer_gen,eval_word]
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]

lemma transfer_natural (H : Bar K →+ Bar K) (g : Q →* R) (z : Bar (K × Q)) :
    push ((MonoidHom.id K).prodMap g) (transfer Q H z) =
      transfer R H (push ((MonoidHom.id K).prodMap g) z) := by
  suffices e : (push ((MonoidHom.id K).prodMap g)).comp (transfer Q H) =
      (transfer R H).comp (push ((MonoidHom.id K).prodMap g)) from DFunLike.congr_fun e z
  apply ext_gen
  intro ts
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,transfer_gen,push_gen,transfer_gen,cuts_map]
  change _ = cuts (test H) (ts.map (Prod.map id g))
  rw [cuts_reindex]
  apply cuts_congr
  intro xs ys _
  rw [test,cross_natural,push_id,push_gen,List.map_id]
  rfl

lemma transfer_level (H : Bar K →+ Bar K) {n : ℕ} {z : Bar (K × Q)}
    (hz : z ∈ level (Chart.second K Q) n) :
    transfer Q H z ∈ level (Chart.second K Q) n := by
  apply map_of_span _ hz
  rintro w ⟨ts,l,rfl⟩
  rw [transfer_gen]
  apply cuts_mem
  intro xs ys c
  exact cross_level _ (lt_of_le_of_lt c.steps_suffix l)

lemma transfer_base {H : Bar K →+ Bar K} (h : Raises H) (z : Bar (K × Q)) :
    Chart.base K Q (transfer Q H z) = 0 := by
  suffices e : (Chart.base K Q).comp (transfer Q H) = 0 from DFunLike.congr_fun e z
  apply ext_gen
  intro ts
  rw [AddMonoidHom.comp_apply,transfer_gen,cuts_map,AddMonoidHom.zero_apply]
  apply cuts_zero
  intro xs ys c
  have l := c.left_pos
  exact cross_base (h (xs.length-1) _ (gen_grade (by omega))) _

lemma transfer_grade {H : Bar K →+ Bar K} {k : ℕ}
    (h : ∀ n, ∀ z ∈ grade K n, H z ∈ grade K (n+k)) {n : ℕ} {z : Bar (K × Q)}
    (hz : z ∈ grade _ n) : transfer Q H z ∈ grade _ (n+k) := by
  apply map_of_span _ hz
  rintro w ⟨ts,l,rfl⟩
  rw [transfer_gen]
  apply cuts_mem
  intro xs ys c
  have lu := c.left_pos
  have lv := c.right_pos
  have t := c.length
  have e : n+k = (xs.length-1+k) + (ys.length-1) := by omega
  rw [e]
  exact cross_grade (h _ _ (gen_grade (by omega))) (by omega)

lemma eval_left (H : Bar K →+ Bar K) (vs : List Q) (z : Raw K) :
    evalList (fun us => test H us vs) z = cross (H (raw _ z)) (gen vs) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs => exact eval_word _ _
  | neg _ ih => simp only [map_neg,AddMonoidHom.neg_apply,ih]
  | add _ _ ih ik => simp only [map_add,AddMonoidHom.add_apply,ih,ik]

lemma eval_right (H : Bar K →+ Bar K) (us : List K) (z : Raw Q) :
    evalList (test H us) z = cross (H (gen us)) (raw _ z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs => exact eval_word _ _
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]

/-- The two vertical operators of odd degree have opposite horizontal
signs. The horizontal terms cancel in the homotopy identity. -/
lemma test_identity {H : Bar K →+ Bar K} (h : Raises H)
    {us : List K} (hu : 0 < us.length) (vs : List Q) :
    diff _ (test H us vs) + deriv (test H) us vs =
      raw _ (shuffle us vs) - test (low K) us vs - test (remnant H) us vs := by
  have hh : H (gen us) ∈ grade K us.length := by
    have e := h (us.length - 1) (gen us) (gen_grade (by omega))
    rwa [Nat.sub_add_cancel hu] at e
  rw [deriv,eval_left,eval_right,← diff_gen,← diff_gen,test,cross_diff hh,← cross_gen,
    test,test,remnant_apply]
  simp only [map_sub,AddMonoidHom.sub_apply]
  abel

lemma test_low (ts : List (K × Q)) :
    cuts (test (low K)) ts = push (MonoidHom.inr K Q) (Chart.base K Q (gen ts)) := by
  cases ts with
  | nil => simp
  | cons p ts =>
    rw [cuts_cons]
    have e : cuts (fun us => test (low K) (p.1::us)) ts = 0 := by
      apply cuts_zero
      intro us vs c
      cases us with
      | nil => exact (c.left_ne rfl).elim
      | cons x xs => simp [test,low_higher]
    rw [e,add_zero,test,low_singleton,Chart.base,push_gen]
    have t : gen [p.1] = gen [(1:K)] := by
      have u := gen_translate [(1 : K)] p.1
      rwa [List.map_cons,List.map_nil,one_mul] at u
    rw [t,cross_left_unit]
    rfl

theorem transfer_identity {H : Bar K →+ Bar K} (h : Raises H) (ts : List (K × Q)) :
    diff _ (transfer Q H (gen ts)) + transfer Q H (diff _ (gen ts)) =
      raw _ (cuts shuffle ts) - push (MonoidHom.inr K Q) (Chart.base K Q (gen ts)) -
        transfer Q (remnant H) (gen ts) := by
  have e := cuts_boundary (test H) ts
  have l : test H [] (ts.map Prod.snd) = 0 := by simp [test]
  have r : test H (ts.map Prod.fst) ([] : List Q) = 0 := by simp [test]
  rw [l,r,map_zero,add_zero,sub_zero] at e
  rw [diff_gen,transfer_raw,← e,transfer_gen,cuts_map,← cuts_add,← test_low,
    transfer_gen,cuts_map,← cuts_sub,← cuts_sub]
  exact cuts_congr (fun _ _ c => test_identity h c.left_pos _)

def correction (Q : Type) [Group Q] (m : ℕ) (H : Bar K →+ Bar K) :
    Bar (K × Q) →+ Bar (K × Q) := prismBar K Q m + transfer Q H

lemma correction_grade {H : Bar K →+ Bar K} (h : Raises H) (m : ℕ)
    {n : ℕ} {z : Bar (K × Q)} (hz : z ∈ grade _ n) : correction Q m H z ∈ grade _ (n+1) :=
  AddSubgroup.add_mem _ (prism_grade m hz) (transfer_grade h hz)

lemma correction_level (H : Bar K →+ Bar K) (m : ℕ) {n : ℕ} {z : Bar (K × Q)}
    (hz : z ∈ level (Chart.second K Q) n) : correction Q m H z ∈ level (Chart.second K Q) n :=
  AddSubgroup.add_mem _ (prism_level m hz) (transfer_level H hz)

lemma correction_base {H : Bar K →+ Bar K} (h : Raises H) (m : ℕ) {z : Bar (K × Q)}
    (hz : Chart.base K Q z = 0) : Chart.base K Q (correction Q m H z) = 0 := by
  rw [correction,AddMonoidHom.add_apply,map_add,prism_base m hz,transfer_base h,add_zero]

lemma correction_natural (H : Bar K →+ Bar K) (m : ℕ) (g : Q →* R) (z : Bar (K × Q)) :
    push ((MonoidHom.id K).prodMap g) (correction Q m H z) =
      correction R m H (push ((MonoidHom.id K).prodMap g) z) := by
  rw [correction,correction,AddMonoidHom.add_apply,AddMonoidHom.add_apply,map_add,
    prism_natural,transfer_natural]

theorem correction_identity {H : Bar K →+ Bar K} (h : Raises H) {m n : ℕ} (l : n+1 ≤ m)
    {z : Bar (K × Q)} (hz : z ∈ grade _ n) :
    diff _ (correction Q m H z) + correction Q m H (diff _ z) =
      z - push (MonoidHom.inr K Q) (Chart.base K Q z) - transfer Q (remnant H) z := by
  induction hz using AddSubgroup.closure_induction with
  | zero => simp
  | neg _ _ ih => simp only [map_neg]; rw [eq_sub_of_add_eq ih]; abel
  | add _ _ _ _ ih ik => simp only [map_add]; rw [eq_sub_of_add_eq ih,eq_sub_of_add_eq ik]; abel
  | mem w hw =>
    obtain ⟨ts,e,rfl⟩ := hw
    rw [correction,AddMonoidHom.add_apply,AddMonoidHom.add_apply,map_add,add_add_add_comm,
      prism_boundary m (e.le.trans l),transfer_identity h]
    abel

end

end HaefligerThurston.Tail.AW
