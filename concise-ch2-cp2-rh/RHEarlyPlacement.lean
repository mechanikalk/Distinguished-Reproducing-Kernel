import RHEarlyChange

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- Carry a contact to the reference direction without changing a
    single reading of any cell. This constructs the motion whose
    existence was previously required by the placement test. -/
theorem early_placement (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (diag : ∀ x a, Q x e → RawRead Q e x x a → Origin Q a → False) (xe : Q x e) :
    ∃ V a, Bridge Q Q V ∧ V x a ∧ Aligned Q e a ∧
      ∀ {y z u v}, V y u → V z v → ∀ b, RawRead Q e y z b ↔ RawRead Q e u v b := by
  obtain ⟨H,G,c,p,cx,cc⟩ := early_unitize sym loop zero rot fe whole cover both slide oe diag xe
  obtain ⟨d,cd⟩ := rot.1.left c
  have ortho := early_orthogonal sym loop zero rot whole cc cd
  obtain ⟨left,right,keep⟩ := early_change sym loop zero rot fe whole cover both slide oe ortho
    (early_basis_separate sym loop zero rot fe whole cover both slide oe diag xe p cx cd)
  let V := fun y u => Contact.Match Q c y e u ∧ Contact.Match Q d y f u
  have map : Bridge Q Q V :=
    ⟨left,right,fun {y z u v} h k => keep h k _ _ (repeat_paired.mpr (sc_refl Q)) y u rfl rfl⟩
  have base := early_orthogonal sym loop zero rot whole ((rot.1.edge fe fe).mpr loop) fe
  have ce : V c e := ⟨ortho.1.2.1,raw_chain ortho.2.2.2.2.1 (raw_flip base.2.2.1.2.1)⟩
  obtain ⟨a,xa⟩ := map.left x
  have ea := (ir_aligned map ce xa).mp ((p.1.2.2 cx c).mp am_unit)
  have run := ((raw_whole sym loop).mp whole).1
  refine ⟨V,a,map,xa,ea,?_⟩
  intro y z u v h k b
  have eq := keep h k
  exact ⟨fun r => raw_of_match sym loop run r.1 (raw_chain (raw_flip eq) r.2.1),
    fun r => raw_of_match sym loop run r.1 (raw_chain eq r.2.1)⟩

/-- The original directional formulation of placement follows
    with the very same transport in both slots. -/
theorem early_transport (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (diag : ∀ x a, Q x e → RawRead Q e x x a → Origin Q a → False) :
    ∀ x, Q x e → ∃ U V a i, ContactTransport Q U V ∧
      U x a ∧ U e i ∧ Q a i ∧ ∀ t, Contact.A Q f t → ¬ Q a t := by
  intro x xe
  obtain ⟨V,a,map,xa,ea,_⟩ := early_placement sym loop zero rot fe whole cover both slide oe diag xe
  obtain ⟨i,ei⟩ := map.left e
  have run := ((raw_whole sym loop).mp whole).1
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  refine ⟨V,V,a,i,contact_transport map,xa,ei,(map.edge xa ei).mp xe,
    ?_⟩
  have quiet := hs_axis_quiet sym rot fe zero
    (fun q => hs_closure_axes zero sym (repeat_closure sym loop run) q) off ea
  have same : Same Q f a o := fun t ft =>
    ⟨fun h => (quiet t ft h).elim,fun h => (zero t h).elim⟩
  exact fun t ft hit => zero t (((frame_directional sym).mpr same t ft).mp hit)

#print axioms early_placement
#print axioms early_transport
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
