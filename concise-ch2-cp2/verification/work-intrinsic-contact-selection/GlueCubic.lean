import StreamModels

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionGlue
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {p q u v l m t w k : F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)
open SectionLimit SectionBalance
variable {r s : F}

/-- The reciprocal excess is a norm times a represented scalar. -/
theorem twin_gap (hr : Cone r) (hs : Cone s) (rs : r*s=𝟙) :
    Cone (r+s + -two) ∧ (r+s + -two = 𝟘 ↔ r=𝟙) := by
  have id : r+s + -two = (r + -𝟙)*(r + -𝟙)*s := by
    calc
      _ = r*(r*s) + s + -(two*(r*s)) := by rw [rs,mul1,mul1]
      _ = _ := by fring [two]
  have fix : (r + -𝟙)† = r + -𝟙 := by rw [cjA,cjN,cj1,cone_fixed hr]
  rw [id]
  refine ⟨cone_prod (cone_sq fix) hs,?_,?_⟩
  · intro z
    have ns : s≠𝟘 := fun e => Fld.one_ne_zero (rs.symm.trans (by rw [e,mul_zero]))
    rcases Fld.dec (r + -𝟙) 𝟘 with e|ne
    · exact neg_inj (neg_unique e).symm
    exact (mul_ne (mul_ne ne ne) ns z).elim
  intro e
  rw [e,addN,zero_mul,zero_mul]

/-- For reciprocal inputs the two shifted factors have equal sum and
    product, so their sum of cubes is a polynomial in the sum alone. -/
theorem twin_trace (rs : r*s=𝟙) :
    cu (𝟙+r) + cu (𝟙+s) = (two+(r+s))*(two+(r+s))*((r+s) + -𝟙) := by
  let a := 𝟙+r
  let b := 𝟙+s
  have prod : a*b=a+b := by
    calc
      _ = 𝟙+(r+s)+r*s := by unfold a b; fring
      _ = _ := by rw [rs]; unfold a b; fring
  calc
    _ = (a+b)*((a+b)*(a+b) + -((two+𝟙)*(a*b))) := by change cu a+cu b=_; fring [cu,two]
    _ = (a+b)*(a+b)*((a+b) + -(two+𝟙)) := by rw [prod]; fring
    _ = _ := by
      rw [show a+b=two+(r+s) by unfold a b; fring [two],
        show two+(r+s) + -(two+𝟙)=r+s + -𝟙 by fring]

theorem twin_zero (hr : Cone r) (hs : Cone s) (rs : r*s=𝟙) :
    cu (𝟙 + -r) + cu (𝟙 + -s) = 𝟘 ↔ r=𝟙 := by
  have nz := cone_strict cone_one (cone_join hr hs) Fld.one_ne_zero
  have h : -r * -s = 𝟙 := (show -r * -s = r*s by fring).trans rs
  rw [twin_trace h, show two + (-r + -s) = -(r+s + -two) by fring,
    show -r + -s + -𝟙 = -(𝟙+(r+s)) by fring,
    show -(r+s + -two) * -(r+s + -two)=(r+s + -two)*(r+s + -two) by fring,
    mul_neg]
  refine Iff.trans ?_ (twin_gap hr hs rs).2
  constructor
  · intro e
    rcases Fld.dec (r+s + -two) 𝟘 with z|ne
    · exact z
    exact (mul_ne (mul_ne ne ne) nz (neg_inj (e.trans neg_zero.symm))).elim
  intro e
  rw [e,zero_mul,zero_mul,neg_zero]

theorem twin_excess_eq (rs : r*s=𝟙) :
    cu (𝟙+r) + cu (𝟙+s) + -(cu two + cu two) =
      (r+s + -two)*(two*two + ((two+(r+s)) + (two+(r+s))*(two+(r+s)))) := by
  rw [twin_trace rs]
  generalize r+s=t
  fring [cu,two]

theorem twin_excess (hr : Cone r) (hs : Cone s) (rs : r*s=𝟙) :
    Cone (cu (𝟙+r) + cu (𝟙+s) + -(cu two + cu two)) := by
  have ht := cone_join cone_two (cone_join hr hs)
  rw [twin_excess_eq rs]
  exact cone_prod (twin_gap hr hs rs).1
    (cone_join (cone_prod cone_two cone_two) (cone_join ht (cone_prod ht ht)))

theorem twin_mass (hr : Cone r) (hs : Cone s) (rs : r*s=𝟙) :
    cu (𝟙+r) + cu (𝟙+s) = cu two + cu two ↔ r=𝟙 := by
  have ht := cone_join cone_two (cone_join hr hs)
  have nz := cone_strict (cone_prod cone_two cone_two)
    (cone_join ht (cone_prod ht ht)) (mul_ne two_ne two_ne)
  have id := twin_excess_eq rs
  refine Iff.trans ?_ (twin_gap hr hs rs).2
  constructor
  · intro eq
    rw [eq,addN] at id
    exact mul_cancel nz ((mulC _ _).trans (id.symm.trans (mul_zero _).symm))
  intro eq
  rw [eq,zero_mul] at id
  exact neg_inj (neg_unique id).symm

#print axioms twin_gap
#print axioms twin_trace
#print axioms twin_zero
#print axioms twin_excess_eq
#print axioms twin_excess
#print axioms twin_mass
end Concise.FieldModel.SectionGlue
