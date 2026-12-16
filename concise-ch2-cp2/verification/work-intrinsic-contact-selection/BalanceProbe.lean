import BalanceChart

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionBalance
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {p q u v l m t w : F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)

/-- One compact diagonal tests a given nonzero norm w. The scale a
    and the test point use only field arithmetic and the involution. -/
theorem norm_probe (cw : Cone w) (nw : w≠𝟘) :
    ∃ (v : Pt F) (a : F), Cone a ∧ a*a=w*(compactPoint v v).1 := by
  obtain ⟨z,norm⟩ := (show ∃ z : F, z*z†=w from cw)
  let k := Fld.inv (two*w)
  let b := (w + -𝟙)*k
  let v : Pt F := (z*b,𝟘)
  let t := (w+𝟙)*Fld.inv two
  let c := 𝟙+h v v
  have div : two*w*k=𝟙 := mulI (mul_ne two_ne nw)
  have fw := cone_fixed cw
  have fk := self_conj_inv (cone_fixed (cone_prod cone_two cw)) div
  have fb : b†=b := by unfold b; rw [cjM,cjA,cjN,cj1,fw,fk]
  have hi : two*t=w+𝟙 := by unfold t; rw [mul_left_comm,mulI two_ne,mul1]
  have lo : two*w*b=w + -𝟙 := by unfold b; rw [mul_left_comm,div,mul1]
  have hv : h v v = w*(b*b) := by
    change z*b*(z*b)† + 𝟘*𝟘† = w*(b*b)
    rw [cjM,fb,←norm]
    fring
  have eq : t*t = w*c := by
    apply mul_cancel (mul_ne two_ne two_ne)
    unfold c
    rw [hv]
    calc
      _ = (two*t)*(two*t) := by fring
      _ = two*two*w + (two*w*b)*(two*w*b) := by rw [hi,lo]; fring [two]
      _ = _ := by fring
  have pt := cone_prod (cone_join cw cone_one) (cone_inv cone_two (mulI two_ne))
  obtain ⟨s,hs⟩ := PhaseGrowth.norm_witness v
  have pc : Cone c := cone_join cone_one ⟨s,hs⟩
  refine ⟨v,t*c,cone_prod pt pc,?_⟩
  change t*c*(t*c)=w*(c*c*c)
  calc
    _ = t*t*(c*c) := by fring
    _ = _ := by rw [eq]; fring

/-- A point common to the whole family of nested intervals on each
    compact diagonal is equivalent to a positive square root operation
    in the norm cone, stated without choosing such a function. -/
theorem table_balance_iff (uniq : Range.Unique (Entries (compactPoint (F:=F)))) :
    (∀ v : Pt F, ∃ p, Between (invDiag v) p) ↔
    ∀ w : F, Cone w → ∃ r : F, Cone r ∧ r*r=w := by
  constructor
  · intro all w hw
    rcases Fld.dec w 𝟘 with z|nw
    · exact ⟨𝟘,cone_zero,(zero_mul _).trans z.symm⟩
    obtain ⟨v,a,ha,eq⟩ := norm_probe hw nw
    obtain ⟨p,meeting⟩ := all v
    obtain ⟨hp,h⟩ := (chart_meet uniq v p).mp meeting
    refine ⟨a*p,cone_prod ha hp,?_⟩
    calc
      _ = a*a*(p*p) := by fring
      _ = w := by rw [eq,mulA,h,mul1]
  intro roots v
  obtain ⟨hq,small,nq,_⟩ := inv_data v
  obtain ⟨p,cp,sq⟩ := roots _ hq
  exact ⟨p,root_enclosed hq small nq cp sq⟩

#print axioms norm_probe
#print axioms table_balance_iff
end Concise.FieldModel.SectionBalance
