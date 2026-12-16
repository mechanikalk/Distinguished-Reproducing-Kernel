import RangeModel
import ClaudeReproduce

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.ClaudeModel.CycleForms
open Fld
variable {F : Type} [Fld F]

def hhMinus (x y : P3 F) : F :=
  x.1 * y.1† + -(x.2.1 * y.2.1†) + -(x.2.2 * y.2.2†)

/-- Only the lower block has been specified. The function l can be arbitrary. -/
def off (v : Pt F) (l : Pt F → F) (x : P3 F) : P3 F :=
  (l x.2, x.1*v.1, x.1*v.2)

def boost (v : Pt F) := off v (fun y => y.1*v.1† + y.2*v.2†)

def compact (v : Pt F) := off v (fun y => -(y.1*v.1† + y.2*v.2†))

theorem boost_self (v : Pt F) (x y : P3 F) :
    hh (boost v x) y = hh x (boost v y) := by
  dsimp only [hh, boost, off]
  fring

theorem compact_skew (v : Pt F) (x y : P3 F) :
    hh (compact v x) y = -(hh x (compact v y)) := by
  dsimp only [hh, compact, off]
  fring

theorem compact_self_minus (v : Pt F) (x y : P3 F) :
    hhMinus (compact v x) y = hhMinus x (compact v y) := by
  dsimp only [hhMinus, compact, off]
  fring

theorem boost_skew_minus (v : Pt F) (x y : P3 F) :
    hhMinus (boost v x) y = -(hhMinus x (boost v y)) := by
  dsimp only [hhMinus, boost, off]
  fring

/-- A test against the first homogeneous axis determines the missing block. -/
theorem boost_iff (v : Pt F) (l : Pt F → F) :
    (∀ x y, hhMinus (off v l x) y + hhMinus x (off v l y) = 𝟘) ↔
      ∀ z, l z = z.1*v.1† + z.2*v.2† := by
  constructor
  · intro keep z
    have eq : -(z.1*v.1† + z.2*v.2†) + l z = 𝟘 := by
      refine Eq.trans ?_ (keep (𝟘,z) (𝟙,𝟘,𝟘))
      dsimp only [hhMinus, off]
      fring
    exact (neg_unique eq).trans (neg_neg _)
  intro hl x y
  have atPoint (u : P3 F) : off v l u = boost v u := by
    unfold boost off
    rw [hl u.2]
  rw [atPoint x,atPoint y,boost_skew_minus,neg_add]

theorem compact_iff (v : Pt F) (l : Pt F → F) :
    (∀ x y, hh (off v l x) y + hh x (off v l y) = 𝟘) ↔
      ∀ z, l z = -(z.1*v.1† + z.2*v.2†) := by
  constructor
  · intro keep z
    apply neg_unique
    refine Eq.trans ?_ (keep (𝟘,z) (𝟙,𝟘,𝟘))
    dsimp only [hh, off]
    fring
  intro hl x y
  have atPoint (u : P3 F) : off v l u = compact v u := by
    unfold compact off
    rw [hl u.2]
  rw [atPoint x,atPoint y,compact_skew,neg_add]

#print axioms hhMinus
#print axioms off
#print axioms boost
#print axioms compact
#print axioms boost_self
#print axioms compact_skew
#print axioms compact_self_minus
#print axioms boost_skew_minus
#print axioms boost_iff
#print axioms compact_iff
end Concise.ClaudeModel.CycleForms
