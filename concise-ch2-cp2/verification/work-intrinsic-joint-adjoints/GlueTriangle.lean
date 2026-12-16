import GlueSigned
import GluePropagation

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
open SectionBalance SectionLimit CycleForms PhaseGrowth
open NativeIncidencePlane (Radial)
variable {X Y Z U V W : Pt F}

/-- Three compact zero cells are available before choosing any turn. -/
theorem compact_triangle (F : Type) [Fld F] :
    ∃ X Y Z : Pt F, compactPoint X Y=po ∧ compactPoint Y Z=po ∧ compactPoint Z X=po := by
  refine ⟨pe,(-𝟙,𝟙),(-𝟙,-two),(zero_cell _ _).mpr ?_,(zero_cell _ _).mpr ?_,
    (zero_cell _ _).mpr ?_⟩ <;> unfold Q <;> fring [h,pe,two]

/-- The third edge makes the two neighbours of each vertex carry
    the same multiplier. The three compact zeros fix its norm. -/
theorem triangle_unit
    (old : compactPoint X Y=po ∧ compactPoint Y Z=po ∧ compactPoint Z X=po)
    (next : compactPoint U V=po ∧ compactPoint V W=po ∧ compactPoint W U=po)
    (xu : Radial (fun x y : Pt F => compactPoint x y=po) X U)
    (yv : Radial (fun x y : Pt F => compactPoint x y=po) Y V)
    (zw : Radial (fun x y : Pt F => compactPoint x y=po) Z W) :
    ∃ a : F, a*a†=𝟙 ∧ U=sm a X ∧ V=sm a Y ∧ W=sm a Z := by
  have scale {x y u : Pt F} (xy : Q x y)
      (rad : Radial (fun x y : Pt F => compactPoint x y=po) x u) :
      ∃ a, u=sm a x := by
    apply dep (fun e => not_Q_po y (e ▸ xy))
    apply radial_det
    rcases rad with e|no
    · exact .inl e
    exact .inr fun ⟨z,f,g⟩ => no ⟨z,(zero_cell _ _).mpr f,(zero_cell _ _).mpr g⟩
  have xy := (zero_cell _ _).mp old.1
  have yz := (zero_cell _ _).mp old.2.1
  have zx := (zero_cell _ _).mp old.2.2
  obtain ⟨a,rfl⟩ := scale xy xu
  obtain ⟨b,rfl⟩ := scale yz yv
  obtain ⟨c,rfl⟩ := scale zx zw
  have ab := (adjacent_scales xy).mp ((zero_cell _ _).mp next.1)
  have bc := (adjacent_scales yz).mp ((zero_cell _ _).mp next.2.1)
  have ac := (adjacent_scales (Q_symm zx)).mp (Q_symm ((zero_cell _ _).mp next.2.2))
  have nc : c†≠𝟘 := fun z => Fld.one_ne_zero (ac.symm.trans (by rw [z,mul_zero]))
  have na : a≠𝟘 := fun z => Fld.one_ne_zero (ac.symm.trans (by rw [z,zero_mul]))
  have e : a=b := mul_cancel nc ((mulC _ _).trans ((ac.trans bc.symm).trans (mulC _ _)))
  have f : b=c := by
    have k := congrArg Fld.conj (mul_cancel na (ab.trans ac.symm))
    exact (cjJ b).symm.trans (k.trans (cjJ c))
  subst c
  subst b
  exact ⟨a,ab,rfl,rfl,rfl⟩

/-- One nested pole orients the common unit into a quarter turn.
    No transition rule away from the six tested points is required. -/
theorem triangle_rigidity
    (old : compactPoint X Y=po ∧ compactPoint Y Z=po ∧ compactPoint Z X=po)
    (next : compactPoint U V=po ∧ compactPoint V W=po ∧ compactPoint W U=po)
    (xu : Radial (fun x y : Pt F => compactPoint x y=po) X U)
    (yv : Radial (fun x y : Pt F => compactPoint x y=po) Y V)
    (zw : Radial (fun x y : Pt F => compactPoint x y=po) Z W)
    (pole : negPoint (compactPoint U X) (negPoint U X)=po) :
    ∃ i : F, i*i= -𝟙 ∧ i† = -i ∧ U=sm i X ∧ V=sm i Y ∧ W=sm i Z ∧
      CycleForms.Compatible (sm i) := by
  obtain ⟨i,unit,rfl,rfl,rfl⟩ := triangle_unit old next xu yv zw
  have nx : X ≠ po := fun e => not_Q_po Y (e ▸ (zero_cell X Y).mp old.1)
  have sk := (pole_on_ray nx).mp pole
  have sq : i*i= -𝟙 := by rw [sk,mul_neg] at unit; rw [←unit,neg_neg]
  exact ⟨i,sq,sk,rfl,rfl,rfl,(exact_iff _).mpr ⟨i,sq,sk,fun _ => rfl⟩⟩

#print axioms compact_triangle
#print axioms triangle_unit
#print axioms triangle_rigidity
end Concise.FieldModel.SectionGlue
