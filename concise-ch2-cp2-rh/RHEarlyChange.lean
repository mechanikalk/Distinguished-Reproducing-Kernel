import RHEarlyExpansion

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


/-- A second orthogonal pair that separates rows gives a change
    preserving the entire table. The relation between the two frames
    is just equality of the two corresponding readings. -/
theorem early_change (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (ortho : RawRead Q e i i e ∧ RawRead Q e j j e ∧ RawRead Q e i j o ∧ RawRead Q e j i o)
    (sep : ∀ {p q}, Contact.Match Q i p i q → Contact.Match Q j p j q → SameRow Q p q) :
    let V := fun x y => Contact.Match Q i x e y ∧ Contact.Match Q j x f y
    (∀ x, ∃ u, V x u) ∧ (∀ u, ∃ x, V x u) ∧
      ∀ {x y p q}, V x p → V y q → Contact.Match Q x y p q := by
  obtain ⟨run,total⟩ := (raw_whole sym loop).mp whole
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => rot.2 f e fe e (frame_direction.mp (all f)) loop
  have ff := (rot.1.edge fe fe).mpr loop
  obtain ⟨ff',ee,fo,eo⟩ := early_orthogonal sym loop zero rot whole ff fe
  have base : RawRead Q e e e e ∧ RawRead Q e f f e ∧ RawRead Q e e f o ∧ RawRead Q e f e o :=
    ⟨ee,ff',eo,fo⟩
  have det : ∀ {p q}, Contact.Match Q e p e q → Contact.Match Q f p f q → SameRow Q p q :=
    fun {p q} a b => both p q (raw_agree sym loop run a)
      ((frame_directional sym).mpr (early_transverse_agree sym loop rot fe run b))
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨a,ix⟩ := total i x
    obtain ⟨b,jx⟩ := total j x
    obtain ⟨_,_,y,_,_,_,ey,fy⟩ := early_synthesis sym loop zero rot fe whole cover both slide oe
      base ix.1 jx.1
    exact ⟨y,raw_chain ix.2.1 (raw_flip ey.2.1),raw_chain jx.2.1 (raw_flip fy.2.1)⟩
  · intro y
    obtain ⟨a,ey⟩ := total e y
    obtain ⟨b,fy⟩ := total f y
    obtain ⟨_,_,x,_,_,_,ix,jx⟩ := early_synthesis sym loop zero rot fe whole cover both slide oe
      ortho ey.1 fy.1
    exact ⟨x,raw_chain ix.2.1 (raw_flip ey.2.1),raw_chain jx.2.1 (raw_flip fy.2.1)⟩
  intro x y p q xp yq
  obtain ⟨a,xi⟩ := total x i
  obtain ⟨b,xj⟩ := total x j
  obtain ⟨c,iy⟩ := total i y
  obtain ⟨d,jy⟩ := total j y
  have pe := raw_of_match sym loop run xi.1
    (raw_chain (raw_flip (raw_transpose sym xp.1)) xi.2.1)
  have pf := raw_of_match sym loop run xj.1
    (raw_chain (raw_flip (raw_transpose sym xp.2)) xj.2.1)
  have eq := raw_of_match sym loop run iy.1 (raw_chain (raw_flip yq.1) iy.2.1)
  have fq := raw_of_match sym loop run jy.1 (raw_chain (raw_flip yq.2) jy.2.1)
  obtain ⟨u,ca⟩ := early_total sym loop run zero iy.1 a
  obtain ⟨v,db⟩ := early_total sym loop run zero jy.1 b
  have eu := early_product_axis sym loop run zero off ca xi.1
  obtain ⟨z,sum⟩ := axis_sum_total sym loop zero run slide oe (frame_direction.mp eu) v
  have xy := early_expansion sym loop zero rot fe whole cover both slide oe
    ortho sep xi xj iy jy ca db sum
  have pq := early_expansion sym loop zero rot fe whole cover both slide oe
    base det pe pf eq fq ca db sum
  exact raw_chain xy.2.1 (raw_flip pq.2.1)

#print axioms early_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
