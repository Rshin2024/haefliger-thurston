import SlitMove

/-!
# Endpoint cancellation inside the narrower support subgroup
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.Profile
open Rapid Filter ThinArray.Internal Tail Tail.Bar

variable {I P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {a b : Weight I} {T : Track a b ℝ} {A : Profile I P} {p : ℕ}

def start (A : Profile I P) (T : Track a b ℝ) := A.copies T T.valid_start
def stop (A : Profile I P) (T : Track a b ℝ) := A.copies T T.valid_finish

theorem endpoints_equal (hA : A.Realized) (hp : 0 < p) (h : Vanishes (A.group b) p)
    (z : ReducedH (A.group b) p) : rmap (A.start T) p z = rmap (A.stop T) p z := by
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
  apply endpoints (j:=A.copies T hs) (u:=A.copies T hu) (v:=A.copies T hv) h hp
    _ _ (move_block hA hu hv he)
  · intro x
    apply Subtype.ext
    apply T.copies_split hu T.valid_start hs _ _ x.val
    · intro i
      ext j
      have hi := T.count_pos i
      simp only [u,s,Finset.mem_Ico,Finset.mem_union,Finset.mem_singleton]
      omega
    · exact fun i => Finset.disjoint_singleton_left.mpr (by simp [s])
  · intro x
    apply Subtype.ext
    apply T.copies_split hv T.valid_finish hs _ _ x.val
    · intro i
      ext j
      have hi := T.count_pos i
      simp only [v,s,Finset.mem_Icc,Finset.mem_Ico,Finset.mem_union,Finset.mem_singleton]
      omega
    · exact fun i => Finset.disjoint_singleton_left.mpr (by simp [s])

lemma first_start (x : A.group b) : A.first T.collar (A.start T x) = A.relax T.toGap x :=
  Subtype.ext (T.embed_start x.val)

lemma first_stop (hA : A.Realized) (hp : 0 < p) (h : Vanishes (A.group b) p)
    (z : ReducedH (A.group b) p) :
    rmap (A.first T.collar) p (rmap (A.stop T) p z) = rmap (A.relax T.toGap) p z := by
  have e : (A.first T.collar).comp (A.start T) = A.relax T.toGap := MonoidHom.ext first_start
  rw [← endpoints_equal hA hp h z,rmap_comp,e]

end HaefligerThurston.ThinArray.Slit.Profile
