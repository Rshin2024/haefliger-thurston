import HigherRealTorusNormalized
import WallBinomial

/-!
# A single quantified estimate on inhomogeneous template operators

The tests on homogeneous representatives use all right ratios.
Consequently they are unchanged by different constant right translations
of the two projected tuples. This also handles degenerate occurrences.
-/

noncomputable section
namespace HaefligerThurston.Prelim
open Homogeneous IntegralBar Refinement Refinement.Tuples

variable {G X Y : Type} [Group G] [Group X] [AddCommGroup Y]
  {n k m : ℕ} {U V : Set G} {R T : Set (G × G)}

def Ratios (U : Set X) (v : List X) := ∀ g ∈ v, ∀ h ∈ v, g*h⁻¹ ∈ U

def Hall (U : Set G) (n : ℕ) (z : Normal G) :=
  ∃ v : List G, v.length = n+1 ∧ Ratios U v ∧ z = simplex v

def twinMap (G : Type) : Normal (G × G) →+ Normal G :=
  induced Prod.fst - induced Prod.snd

def Twin (R : Set (G × G)) (n : ℕ) (z : Normal G) :=
  ∃ v : List (G × G), v.length = n+1 ∧ Ratios R v ∧ z = twinMap G (simplex v)

omit [Group G] in
lemma twin_value (v : List (G × G)) :
    twinMap G (simplex v) = simplex (v.map Prod.fst) - simplex (v.map Prod.snd) := by
  rw [twinMap,AddMonoidHom.sub_apply,induced_simplex,induced_simplex]

lemma Ratios.restrict {U : Set X} {v w : List X} (h : Ratios U v)
    (e : ∀ x ∈ w, x ∈ v) : Ratios U w :=
  fun _ a _ b => h _ (e _ a) _ (e _ b)

lemma Ratios.edges {v : Vec G (n+1)} (h : Ratios U (List.ofFn v)) (i : Fin n) :
    edge v i ∈ U := by
  rw [edge_apply]
  exact h _ (List.mem_ofFn.mpr ⟨_,rfl⟩) _ (List.mem_ofFn.mpr ⟨_,rfl⟩)

lemma Ratios.pairs {v : Vec (G × G) (n+1)} (h : Ratios R (List.ofFn v)) (i : Fin n) :
    (edge (Prod.fst ∘ v) i,edge (Prod.snd ∘ v) i) ∈ R := by
  rw [edge_apply,edge_apply]
  exact h (v i.castSucc) (List.mem_ofFn.mpr ⟨_,rfl⟩)
    (v i.succ) (List.mem_ofFn.mpr ⟨_,rfl⟩)

lemma on_hall {P : Y → Prop} {z : Normal G} (hz : Hall U n z)
    (f : Chains ℤ G n →+ Y)
    (e : ∀ v, (∀ i, v i ∈ U) → Terms P k (f (gen ℤ v))) :
    Terms P (2^(n+1)*k) (f (toBar G n z)) := by
  obtain ⟨v,hv,h,rfl⟩ := hz
  rw [toBar_simplex]
  have ht := alt_packet (S:={x | x ∈ v}) (v:=v) (fun _ hi => hi)
  rw [hv] at ht
  apply ht.map (f.comp (edgeRaw G n))
  rintro _ ⟨w,hw,he,rfl⟩
  obtain ⟨a,rfl⟩ := of_length hw
  rw [AddMonoidHom.comp_apply,edgeRaw_on]
  exact e _ (h.restrict he).edges

lemma on_twin {P : Y → Prop} {z : Normal G} (hz : Twin R n z)
    (f : Chains ℤ G n →+ Y)
    (e : ∀ v w, (∀ i, (v i,w i) ∈ R) → Terms P k (f (gen ℤ v - gen ℤ w))) :
    Terms P (2^(n+1)*k) (f (toBar G n z)) := by
  obtain ⟨v,hv,h,rfl⟩ := hz
  have ht := alt_packet (S:={x | x ∈ v}) (v:=v) (fun _ hi => hi)
  rw [hv] at ht
  let q := (edgeRaw G n).comp (reindex (Prod.fst : G × G → G)) -
    (edgeRaw G n).comp (reindex (Prod.snd : G × G → G))
  have he : toBar G n (twinMap G (simplex v)) = q (alternate v) := by
    rw [twin_value,map_sub,toBar_simplex,toBar_simplex,← alt_natural,← alt_natural]
    rfl
  rw [he]
  apply ht.map (f.comp q)
  rintro _ ⟨w,hw,hs,rfl⟩
  obtain ⟨a,rfl⟩ := of_length hw
  simp only [q,AddMonoidHom.comp_apply,AddMonoidHom.sub_apply,reindex_word,
    List.map_ofFn,edgeRaw_on]
  exact e _ _ (h.restrict hs).pairs

structure Approx (n : ℕ) (U V : Set G) (R T : Set (G × G)) (k : ℕ) where
  now : Chains ℤ G (n+1) →+ Chains ℤ G (n+2)
  prior : Chains ℤ G n →+ Chains ℤ G (n+1)
  fill : ∀ v : Vec G (n+1), (∀ i, v i ∈ U) →
    Terms (Hall V (n+2)) k (back G (n+2) (now (gen ℤ v)))
  residual : ∀ v : Vec G (n+1), (∀ i, v i ∈ U) →
    Terms (Twin T (n+1)) k (back G (n+1)
      (gen ℤ v - IntegralBar.d (now (gen ℤ v)) - prior (IntegralBar.d (gen ℤ v))))
  paired : ∀ v w : Vec G n, (∀ i, (v i,w i) ∈ R) →
    Terms (Twin T (n+1)) k (back G (n+1) (prior (gen ℤ v - gen ℤ w)))

namespace Approx
variable (P : Approx n U V R T k)

def forward := (back G (n+2)).comp (P.now.comp (toBar G (n+1)))
def previous := (back G (n+1)).comp (P.prior.comp (toBar G n))
def reduce : Chains ℤ G (n+1) →+ Chains ℤ G (n+1) :=
  AddMonoidHom.id _ - IntegralBar.d.toAddMonoidHom.comp P.now -
    P.prior.comp IntegralBar.d.toAddMonoidHom
def noise := ((back G (n+1)).comp P.reduce).comp (toBar G (n+1))

lemma forward_terms {z : Normal G} (h : Hall U (n+1) z) :
    Terms (Hall V (n+2)) (2^(n+2)*k) (P.forward z) :=
  on_hall h ((back G (n+2)).comp P.now) P.fill

lemma previous_terms {z : Normal G} (h : Twin R n z) :
    Terms (Twin T (n+1)) (2^(n+1)*k) (P.previous z) :=
  on_twin h ((back G (n+1)).comp P.prior) P.paired

lemma noise_terms {z : Normal G} (h : Hall U (n+1) z) :
    Terms (Twin T (n+1)) (2^(n+2)*k) (P.noise z) :=
  on_hall h ((back G (n+1)).comp P.reduce) P.residual

lemma noise_eq {f : Normal G →+ Y} (h : Invariant f)
    {v : List G} (e : v.length = n+2) :
    f (P.noise (simplex v)) =
      f (simplex v - Refinement.Tuples.d G (P.forward (simplex v)) -
        P.previous (Refinement.Tuples.d G (simplex v))) := by
  simp only [noise,reduce,forward,previous,AddMonoidHom.comp_apply,AddMonoidHom.sub_apply,
    AddMonoidHom.id_apply,LinearMap.toAddMonoidHom_coe,map_sub,h.section_id v e,h.chain,toBar_chain]

end Approx
end HaefligerThurston.Prelim
