import FourierMixTags
/-!
# Admission of a centered Bridge slot

At a live level every vertex is reconstituted from the signed old
alphabet. At saturation we use a schedule with the same time, vacuous
symmetry and an inactive clock.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Mix
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open Wall Wall.Tuples Wall.Tuples.Bridge HaefligerThurston.Refinement.Tuples
open Center
open Finsupp hiding some

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {H : Radius}
  {n k j K M l i D p m : ℕ} {s : Schedule ι H n} {U : Set (Lifts ι)}
  {a b : Actual ι} {z : Profile} {P : Wall.Price}
  {h : I → ℕ} {B : Labels h p} {x : I →₀ Normal (Actual ι)}
  {t : Bootstrap.Parameters} {X : Bootstrap.Tower t}

lemma Edge.point (e : Edge s U k K false a 1) (hs : s.sym = ∅) :
    Point s U k K (pick a) := by
  have q := e.close
  rw [pick_one,action_one] at q
  exact ⟨e.left.word,q,by rw [hs];exact fun _ h => False.elim h⟩

namespace Guard
variable {v : Guard s U z P D}

lemma input [Nonempty ι] (hi : i≤D) (hs : s.sym = ∅)
    (a : Account X m U (z.len i)) (b : Mesh X m s)
    (hr : room ι n (z.level i)*s.h ≤ H.val)
    (hk : next ι n (z.level i) (z.len i)+1 ≤ k)
    (ht : s.Live k) (hl : l≤k)
    (u : v.scale.centered (tags z D B) h i l x) :
    s.RawItem (torus ι) (raw s U (z.level i) (z.len i)) B k l x := by
  obtain ⟨j,_,q,hj,⟨S,e,w,hw,hv,rfl⟩,he,rfl⟩ := u
  have h₀ := (origin_le ι n (z.level i) (z.len i)).trans ((Nat.le_succ _).trans hk)
  have ha : q ≤ 2^k := (by omega : q≤k).trans Nat.lt_two_pow_self.le
  refine ⟨single_degree _ _ he (simplex_grade hw),j,w,B.weaken h₀ (hj hi),by omega,by omega,
    fun f hf => ((e.close _ (hv _ hf) _ (hv _ hf)) hi).left,?_,rfl⟩
  intro f hf g hg
  have ef := ((e.localize rfl f (hv f hf)) hi).point hs
  have eg := ((e.localize rfl g (hv g hg)) hi).point hs
  have hq := (e.close f (hv f hf) g (hv g hg)) hi
  have u := ef.pair eg a b hr (s.live_mono (by omega) ht) hq.close
  rw [hq.left.projection,hq.right.projection] at u
  exact s.actual_mono _ hk u

omit [DecidableEq ι] in
lemma every (ι : Type) [Fintype ι] (a : Actual ι) : a ∈ WSym (torus ι) ∅ := by
  obtain ⟨f,hf⟩ := a.property
  exact ⟨f,Subtype.ext hf,fun _ h => False.elim h⟩

lemma inactive {r : Schedule ι H n} (hs : r.sym = ∅) (ho : ¬ r.Live 0)
    {T : Scale.Tags (formalResolution ι H n).index}
    {x : (formalResolution ι H n).index →₀ Normal (Actual ι)}
    (hp : l ≤ p) (hl : p≤k)
    (u : v.scale.centered T (formalResolution ι H n).height i l x) :
    r.RawItem (torus ι) Set.univ ((formalResolution ι H n).labels r (p+1)) k l x := by
  obtain ⟨j,_,q,_,⟨S,_,w,hw,hv,rfl⟩,he,rfl⟩ := u
  have ha : q ≤ 2^k := (by omega : q≤k).trans Nat.lt_two_pow_self.le
  have hb : S ⊆ WSym (torus ι) r.sym := by rw [hs];exact fun _ _ => every _ _
  have hc := witness_off r (torus ι) ho hb k
  refine ⟨single_degree _ _ he (simplex_grade hw),j,w,(labels_all r ho _ _ _).mpr ?_,by omega,
    by omega,fun _ _ => trivial,fun f hf g hg => hc f (hv _ hf) g (hv _ hg),rfl⟩
  rw [hs]
  exact ⟨by omega,Supports.empty _⟩

end Guard
end HaefligerThurston.Fourier.Tower.Mix
