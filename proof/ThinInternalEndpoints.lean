import ThinInternalMove

/-!
# The two endpoint maps agree in the fixed-rate group

The equality holds before applying any subsequent chart. This permits
parameter changes with derivatives of exponential cost at the collar
weight, even if they do not act on the eventual target group itself.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal.Track
open Rapid Filter Real Tail Tail.Bar

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]
  {a b : Weight I} (T : Track a b D) {p : ℕ}

omit [NormedSpace ℝ D] [FiniteDimensional ℝ D] in
lemma valid_start : T.Valid (fun _ => {0}) :=
  fun _ _ h => (Finset.mem_singleton.mp h) ▸ Nat.zero_le _

omit [NormedSpace ℝ D] [FiniteDimensional ℝ D] in
lemma valid_finish : T.Valid (fun i => {T.count i}) :=
  fun _ _ h => (Finset.mem_singleton.mp h).le

def start : tails b D P →* fixed T.collar D P := T.copies T.valid_start

def stop : tails b D P →* fixed T.collar D P := T.copies T.valid_finish

theorem endpoints_equal (hp : 0 < p) (h : Vanishes (tails b D P) p)
    (z : ReducedH (tails b D P) p) : rmap T.start p z = rmap T.stop p z := by
  let u : I → Finset ℕ := fun i => Finset.Ico 0 (T.count i)
  let v : I → Finset ℕ := fun i => Finset.Icc 1 (T.count i)
  let s : I → Finset ℕ := fun i => Finset.Ico 1 (T.count i)
  have hu : T.Valid u := fun _ _ h => (Finset.mem_Ico.mp h).2.le
  have hv : T.Valid v := fun _ _ h => (Finset.mem_Icc.mp h).2
  have hs : T.Valid s := fun _ _ h => (Finset.mem_Ico.mp h).2.le
  have he (i) : v i = (u i).image Nat.succ := by
    ext j
    simp only [u,v,Finset.mem_Icc,Finset.mem_image,Finset.mem_Ico]
    constructor
    · intro hj
      exact ⟨j-1,by omega⟩
    · rintro ⟨k,hk,rfl⟩
      omega
  apply endpoints (j:=T.copies hs) (u:=T.copies hu) (v:=T.copies hv) h hp
    _ _ (T.move_block hu hv he)
  · apply T.copies_split hu T.valid_start hs
    · intro i
      ext j
      have hi := T.count_pos i
      simp only [u,s,Finset.mem_Ico,Finset.mem_union,Finset.mem_singleton]
      omega
    · exact fun i => Finset.disjoint_singleton_left.mpr (by simp [s])
  · apply T.copies_split hv T.valid_finish hs
    · intro i
      ext j
      have hi := T.count_pos i
      simp only [v,s,Finset.mem_Icc,Finset.mem_Ico,Finset.mem_union,Finset.mem_singleton]
      omega
    · exact fun i => Finset.disjoint_singleton_left.mpr (by simp [s])

lemma start_apply (x : arrays b D P) :
    ∀ᶠ i in cofinite, row (T.start (project b x)) i = x.val i := by
  filter_upwards [T.copies_apply T.valid_start x] with i hi
  apply act_inj
  rw [start,hi]
  have h₀ : T.jump P i 0 = 0 := by simp [jump]
  exact funext fun z => by simpa only [h₀,add_zero] using T.paste_singleton i 0 (x.val i) z

def offset (P : Type) [NormedAddCommGroup P] (i : I) : Equiv.Perm (D × P) :=
  slide (T.jump P i (T.count i))

lemma stop_apply (x : arrays b D P) :
    ∀ᶠ i in cofinite, (row (T.stop (project b x)) i).val =
      T.offset P i * (x.val i).val * (T.offset P i)⁻¹ := by
  filter_upwards [T.copies_apply T.valid_finish x] with i hi
  apply eq_mul_inv_iff_mul_eq.mpr
  apply Equiv.ext
  intro z
  change act (row (T.copies T.valid_finish (project b x)) i) (z + T.jump P i (T.count i)) =
    act (x.val i) z + T.jump P i (T.count i)
  rw [hi,T.paste_singleton]

theorem embed_start (x : tails b D P) : embed T.collar (T.start x) = T.toGap.drop x := by
  obtain ⟨x,rfl⟩ := project_surjective b D P x
  apply Subtype.ext
  change (T.start (project b x)).val = germ x.val
  rw [← row_eq,germ_eq]
  exact T.start_apply x

theorem embed_stop (hp : 0 < p) (h : Vanishes (tails b D P) p) (z : ReducedH (tails b D P) p) :
    rmap (embed T.collar) p (rmap T.stop p z) = rmap T.toGap.drop p z := by
  have e : (embed T.collar).comp (T.start (P:=P)) = T.toGap.drop := MonoidHom.ext T.embed_start
  rw [← T.endpoints_equal hp h z,rmap_comp,e]

end HaefligerThurston.ThinArray.Internal.Track
