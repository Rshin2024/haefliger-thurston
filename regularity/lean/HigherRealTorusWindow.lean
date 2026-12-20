import HigherRealTorusLoop

/-! Transport of a uniform window through two weight-preserving
linear maps. They need only preserve brackets on the support subspaces. -/

noncomputable section
namespace HaefligerThurston.TorusJets
open WeightedCE WeightedCE.Grading ExteriorAlgebra

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {G : Grading L} {D : Grading M} {f : L →ₗ[ℚ] M} {g : M →ₗ[ℚ] L}
  {a b : ℤ} {n p : ℕ}

def Preserves (G : Grading L) (D : Grading M) (f : L →ₗ[ℚ] M) :=
  ∀ i, ∀ x ∈ G.G i, f x ∈ D.G i

namespace Preserves

lemma lower (h : Preserves G D f) {x : L} (hx : x ∈ G.lower a) : f x ∈ D.lower a := by
  refine show x ∈ (D.lower a).comap f from Submodule.span_le.mpr ?_ hx
  rintro y ⟨i,hi,hy⟩
  exact pure_lower hi (h i _ hy)

lemma mask (h : Preserves G D f) (N : ℤ) {x : L} (hx : x ∈ G.lower a) :
    D.mask N (f x) = f (G.mask N x) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨t,_,ht⟩ := hy
    have e : G.mask N y = if t < N then y else 0 := mask_pure N (⟨t,y,ht⟩ : Slot G)
    have q : D.mask N (f y) = if t < N then f y else 0 :=
      mask_pure N (⟨t,f y,h t y ht⟩ : Slot D)
    rw [e,q];split <;> simp
  | zero => simp
  | add _ _ _ _ i j => simp only [map_add,i,j]
  | smul _ _ _ i => simp only [map_smul,i]

lemma wedge (h : Preserves G D f) {z : E L} (hz : z ∈ W (G.lower a) p) :
    ExteriorAlgebra.map f z ∈ W (D.lower a) p := map_mem f (fun _ hx => h.lower hx) hz

lemma cut (h : Preserves G D f) (N : ℤ) {z : E L} (hz : z ∈ W (G.lower a) p) :
    D.cut N (ExteriorAlgebra.map f z) = ExteriorAlgebra.map f (G.cut N z) := by
  induction hz using W_induction with
  | scalar c => simp [Grading.cut]
  | add _ _ _ _ _ i j => simp only [map_add,i,j]
  | cons _ x z hx _ i =>
    rw [map_mul,cut_mul,cut_mul,map_mul,map_apply_ι,cut_single,cut_single,
      map_apply_ι,h.mask N hx,i]

lemma window (hf : Preserves G D f) (hg : Preserves D G g)
    {H : E M →ₗ[ℚ] E M} (h : Window D a b n H) :
    Window G a b n (WeightedCE.transport f H g) := by
  constructor
  · intro k hk z hz
    exact hg.wedge (h.maps k hk _ (hf.wedge hz))
  · intro k hk z hz w
    rw [transport_apply,transport_apply,← hf.cut _ hz,
      hg.cut _ (h.maps k hk _ (cut_lower _ (hf.wedge hz))),
      hg.cut _ (h.maps k hk _ (hf.wedge hz)), h.desc k hk _ (hf.wedge hz) w]

theorem uniform {I I' : Submodule ℚ L} {J J' : Submodule ℚ M}
    (hf : Preserves G D f) (hg : Preserves D G g)
    (lf : LieOn f I) (lg : LieOn g J')
    (hi : ∀ x ∈ I, f x ∈ J) (ho : ∀ y ∈ J', g y ∈ I')
    (id : ∀ x ∈ I, g (f x) = x) (h : UniformLocal D J J' n) :
    UniformLocal G I I' n := by
  obtain ⟨C,hC,e⟩ := h
  refine ⟨C,hC,?_⟩
  intro b hb
  obtain ⟨H,h₀,hH,w⟩ := e b hb
  exact ⟨_,by rw [transport_apply,map_one,h₀,map_zero],
    hH.transport_back lf lg hi ho id,hf.window hg w⟩

end Preserves
end HaefligerThurston.TorusJets
