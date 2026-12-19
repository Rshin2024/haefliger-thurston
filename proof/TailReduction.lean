import TailTransfer

/-!
# Finite descent in the filtration

The Alexander–Whitney correction is for the product differential. The
extra two terms involving the true differential lower the filtration.
For reducing cycles we take T to be boundaries. For reducing a filling
of a bottom-column cycle we may take T to be all cycles.
-/

namespace HaefligerThurston.Tail.Chart

open Refinement Refinement.Tuples Bar AW

noncomputable section

variable {E K Q J : Type} [Group E] [Group K] [Group Q] {C : Chart E K Q}

def chains (S : AddSubgroup (Bar (K × Q))) (n : ℕ) := grade _ n ⊓ S

def cycles (C : Chart E K Q) (S : AddSubgroup (Bar (K × Q))) (n : ℕ) :=
  chains S n ⊓ C.twisted.ker

def bounds (C : Chart E K Q) (S : AddSubgroup (Bar (K × Q))) (n : ℕ) :=
  (chains S (n+1)).map C.twisted

structure Stable (C : Chart E K Q) (S : AddSubgroup (Bar (K × Q))) : Prop where
  projects : S ≤ (base K Q).ker
  boundary : ∀ z ∈ S, C.twisted z ∈ S
  correct : ∀ (H : Bar K →+ Bar K), Raises H → ∀ m, ∀ z ∈ S, correction Q m H z ∈ S

theorem base_stable (C : Chart E K Q) : Stable C (base K Q).ker where
  projects := le_rfl
  boundary z hz := by
    rw [AddMonoidHom.mem_ker,base_twisted,AddMonoidHom.mem_ker.mp hz,map_zero]
  correct _ h m _ hz := correction_base h m hz

theorem relative_stable
    {Es Qs : J → Type} [∀ j, Group (Es j)] [∀ j, Group (Qs j)]
    {D : ∀ j, Chart (Es j) K (Qs j)} (F : ∀ j, Square C (D j)) :
    Stable C (relative F) where
  projects := inf_le_left
  boundary z hz := by
    obtain ⟨h,k⟩ := (mem_relative F).mp hz
    rw [mem_relative,base_twisted,h,map_zero]
    exact ⟨rfl,fun j => by rw [Square.push_twisted,k,map_zero]⟩
  correct H hh m z hz := by
    obtain ⟨h,k⟩ := (mem_relative F).mp hz
    refine (mem_relative F).mpr ⟨correction_base hh m h, fun j => ?_⟩
    have e : push (F j).prodMap (correction Q m H z) =
        correction (Qs j) m H (push (F j).prodMap z) := correction_natural H m (F j).base z
    rw [e,k,map_zero]

variable {S T : AddSubgroup (Bar (K × Q))} {H : Bar K →+ Bar K}

theorem twisted_grade {n : ℕ} {z : Bar (K × Q)} (h : z ∈ grade _ (n+1)) :
    C.twisted z ∈ grade _ n :=
  relabel_grade _ (diff_grade (relabel_grade _ h))

theorem Stable.bounds_le (h : Stable C S) (n : ℕ) : bounds C S n ≤ cycles C S n := by
  rintro z ⟨w,hw,rfl⟩
  exact ⟨⟨twisted_grade hw.1,h.boundary _ hw.2⟩,twisted_sq _ _⟩

lemma correction_twisted (C : Chart E K Q) (hh : Raises H) {n : ℕ}
    {z : Bar (K × Q)} (hz : z ∈ grade _ n) (h0 : base K Q z = 0) :
    z = C.twisted (correction Q (n+1) H z) + transfer Q (remnant H) z +
        correction Q (n+1) H (C.twisted z) -
        correction Q (n+1) H (C.delta z) - C.delta (correction Q (n+1) H z) := by
  have e := correction_identity hh (le_refl (n+1)) hz
  rw [h0,map_zero,sub_zero] at e
  rw [delta,AddMonoidHom.sub_apply,AddMonoidHom.sub_apply,map_sub,
    eq_sub_of_add_eq e]
  abel

lemma reduce_step (s : Stable C S) (hh : Raises H) {n k r : ℕ}
    (ht : bounds C S n ≤ T) (hkr : k ≤ r) {z : Bar (K × Q)}
    (hz : z ∈ chains S n) (hl : z ∈ level (second K Q) (r+1))
    (hd : C.twisted z ∈ level (second K Q) k)
    (he : transfer Q (remnant H) z ∈ level (second K Q) k ⊔ T) :
    z ∈ level (second K Q) r ⊔ T := by
  rw [correction_twisted C hh hz.1 (s.projects hz.2)]
  apply AddSubgroup.sub_mem
  · apply AddSubgroup.sub_mem
    · apply AddSubgroup.add_mem
      · apply AddSubgroup.add_mem
        · exact AddSubgroup.mem_sup_right (ht
            ⟨_,⟨correction_grade hh _ hz.1,s.correct _ hh _ _ hz.2⟩,rfl⟩)
        · exact sup_le_sup_right (level_mono _ hkr) T he
      · exact AddSubgroup.mem_sup_left (level_mono _ hkr (correction_level _ _ hd))
    · exact AddSubgroup.mem_sup_left (correction_level _ _ (C.delta_lower hl))
  · exact AddSubgroup.mem_sup_left (C.delta_lower (correction_level _ _ hl))

/-- Reduce the filtration to k while retaining the full relative
condition, including the prescribed boundary. -/
theorem reduce (s : Stable C S) (hh : Raises H) {n k : ℕ}
    (ht : bounds C S n ≤ T) (hzT : T ≤ cycles C S n)
    (he : ∀ z ∈ grade (K × Q) n, transfer Q (remnant H) z ∈ level (second K Q) k ⊔ T)
    {z : Bar (K × Q)} (hz : z ∈ chains S n) (hd : C.twisted z ∈ level (second K Q) k) :
    z ∈ level (second K Q) k ⊔ T := by
  suffices lower : ∀ r : ℕ, ∀ x ∈ chains S n, x ∈ level (second K Q) r →
      C.twisted x ∈ level (second K Q) k → x ∈ level (second K Q) k ⊔ T from
    lower (n+1) z hz (grade_level _ hz.1) hd
  intro r
  induction r with
  | zero =>
    intro x _ hx _
    exact AddSubgroup.mem_sup_left (level_mono _ (Nat.zero_le _) hx)
  | succ r ih =>
    intro x hx hl dx
    by_cases h : k ≤ r
    · have e := reduce_step s hh ht h hx hl dx (he _ hx.1)
      obtain ⟨w,hw,v,hv,t⟩ := AddSubgroup.mem_sup.mp e
      have hv' := hzT hv
      have a : w ∈ chains S n := by
        rw [eq_sub_of_add_eq t]
        exact AddSubgroup.sub_mem _ hx hv'.1
      have b : C.twisted w ∈ level (second K Q) k := by
        rw [eq_sub_of_add_eq t,map_sub,AddMonoidHom.mem_ker.mp hv'.2,sub_zero]
        exact dx
      rw [← t]
      exact AddSubgroup.add_mem _ (ih w a hw b) (AddSubgroup.mem_sup_right hv)
    · exact AddSubgroup.mem_sup_left (level_mono _ (by omega) hl)

end

end HaefligerThurston.Tail.Chart
