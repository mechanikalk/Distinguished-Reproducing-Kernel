import ParticleRotationReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f r t : X}
variable {F' G' A' B' T' : X → X → Prop}

/-- Moving the two labels back through one motion gives a complete
    pair again. Its square and mixed product are the pullbacks of
    the two quadratic measurements through that same motion. -/
theorem particle_covariance_pair (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (kt : TableAction K T') (pair : PairResolution Q e o F' G')
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B')
    (ff : SectionProduct Q e o F' F' A') (fg : SectionProduct Q e o F' G' B') :
    ∃ U' V' C' D', PowerSpace Q e o K e U' ∧ PowerSpace Q e o K e V' ∧
      PowerSpace Q e o K r C' ∧ PowerSpace Q e o K r D' ∧
      SectionMove T' U' F' ∧ SectionMove T' V' G' ∧ SectionMove T' C' A' ∧ SectionMove T' D' B' ∧
      PairResolution Q e o U' V' ∧ SectionProduct Q e o U' U' C' ∧ SectionProduct Q e o U' V' D' := by
  obtain ⟨u,v,basis,first,second⟩ := (particle_resolution_labels w kc lp).mp pair
  obtain ⟨p,pu⟩ := kt.onto u
  obtain ⟨q,qv⟩ := kt.onto v
  obtain ⟨lin,_⟩ := hs_action_linear w kc lp (hs_action_reverse kt)
  have frame : PlaneFrame Q e o e p q := ⟨basis.1,
    lin (x:=u) (u:=p) (y:=u) (v:=p) pu pu basis.2.1,
    lin (x:=v) (u:=q) (y:=v) (v:=q) qv qv basis.2.2.1,
    lin (x:=u) (u:=p) (y:=v) (v:=q) pu qv basis.2.2.2⟩
  let U' := fun x a => ap_value Q e o x p a
  let V' := fun x a => ap_value Q e o x q a
  have uf : SectionMove T' U' F' := by
    intro x y xy z
    exact (particle_primitive_move w kc lp kt pu x y xy z).trans (first y z).symm
  have vg : SectionMove T' V' G' := by
    intro x y xy z
    exact (particle_primitive_move w kc lp kt qv x y xy z).trans (second y z).symm
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
  have lt := (hs_same_group sol _).2.mp kt
  have space := particle_power_space w kc lp r
  obtain ⟨C',pc,ca⟩ := particle_space_pull space kt lt pa
  obtain ⟨D',pd,db⟩ := particle_space_pull space kt lt pb
  refine ⟨U',V',C',D',
    (particle_primitive_label w kc two three).mpr ⟨p,fun _ _ => Iff.rfl⟩,
    (particle_primitive_label w kc two three).mpr ⟨q,fun _ _ => Iff.rfl⟩,
    pc,pd,uf,vg,(fun {_ _} xy z => ca _ _ z xy),(fun {_ _} xy z => db _ _ z xy),
    (particle_resolution_labels w kc lp).mpr ⟨p,q,frame,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩,?_,?_⟩
  · intro x a b c xa xb xc
    obtain ⟨y,xy⟩ := kt.total x
    exact ff y a b c ((uf xy a).mp xa) ((uf xy b).mp xb) ((ca x y c xy).mp xc)
  intro x a b c xa xb xc
  obtain ⟨y,xy⟩ := kt.total x
  exact fg y a b c ((uf xy a).mp xa) ((vg xy b).mp xb) ((db x y c xy).mp xc)

#print axioms particle_covariance_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
