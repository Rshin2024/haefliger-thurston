import Range.AParams

/-! Digit prefixes and centers, with the final digit repeated in the tail. -/

noncomputable section
namespace HTRange.A.Digits
open FiniteTransport

variable {p n d B L J : ℕ} {s : Params p n d B L J}

def marker (V : Digits s) : E n := EuclideanSpace.single V.shared 1

def pre (V : Digits s) (a : Addr p) (k : ℕ) : E n :=
  ∑ j ∈ Finset.range k, s.q^j • V.F j a

def center (V : Digits s) (a : Addr p) : E n :=
  V.pre a a.1 + (s.q^a.1 / (1-s.q)) • V.F a.1 a + (s.σ * s.q^a.1) • V.marker

lemma pre_succ (V : Digits s) (a : Addr p) (k : ℕ) :
    V.pre a (k+1) = V.pre a k + s.q^k • V.F k a :=
  Finset.sum_range_succ _ _

end HTRange.A.Digits
