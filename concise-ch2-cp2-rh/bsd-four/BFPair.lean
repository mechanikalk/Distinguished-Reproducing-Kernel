import BFOrbit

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
variable {K L : X → X → X → Prop}


variable {g h A B C D' E F G H J R S T U V W Y Z : X}

theorem bf_orbit (w : rw_marked Q e o f M D P)
    (Wn : IntrinsicSum Q W n o)
    (all : BFExact Q e o K L i p n q c W j k a) : BFOrbit Q e o K L i p n c W := by
  intro x U T rx rU pt tr
  obtain ⟨read,anchor,patterns,rows,compare⟩ := all
  obtain ⟨cover,one⟩ := (rows x U rx rU pt).2 T tr
  have pair : ∃ z V R, ZRational Q e o z ∧ ZRational Q e o V ∧ FibrePoint Q e o c z V ∧
      BPTrace Q e o K L i p z R ∧
      ((SameRow Q x W ∧ BPFromContact Q e o c z) ∨ (¬ SameRow Q x W ∧ BPMatch Q e o n x U z V)) ∧
      ((BPSquare Q e o T ∧ ¬ BPSquare Q e o R) ∨ (¬ BPSquare Q e o T ∧ BPSquare Q e o R)) ∧
      (BFEven Q e o n c W x U ↔ BFEven Q e o n c W z V) := by
    rcases hs_row_cases w x W with eq|ne
    · obtain ⟨_,_,_,z,V,R,_,_,_,_,_,_,_,_,_,rz,rV,onZ,src,rt,sq,yes⟩ := patterns
      obtain ⟨ns,pos⟩ := one.2.2.1.mp (read.2.2.1.1 x W rx eq)
      exact ⟨z,V,R,rz,rV,onZ,rt,.inl ⟨eq,src⟩,.inr ⟨ns,sq⟩,fun _ => yes,fun _ => pos⟩
    obtain ⟨r,xr⟩ := (an_group w).reversible.toProbeSum.total x n
    have nr : ¬ SameRow Q r o := fun eq =>
      ne ((an_group w).cancel (an_swap w xr) (an_swap w Wn) eq)
    obtain ⟨z,V,_,rz,rV,onZ,line,_,_,_,ex,_⟩ := anchor x U r rx rU pt xr nr
    obtain ⟨⟨R,rt⟩,laws⟩ := rows z V rz rV onZ
    exact ⟨z,V,R,rz,rV,onZ,rt,.inr ⟨ne,line⟩,bf_flip one (laws R rt).2 cover ex⟩
  obtain ⟨z,V,R,rz,rV,onZ,rt,line,flip,same⟩ := pair
  refine ⟨z,V,R,rz,rV,onZ,rt,line,?_,flip,same,?_⟩
  · intro rel
    have eq := ((compare x U z V T R rx rU pt rz rV onZ tr rt).2.mp rel).1
    rcases flip with ⟨yes,no⟩|⟨no,yes⟩
    · exact no (eq.mp yes)
    exact no (eq.mpr yes)
  intro y Y ry rY onY
  obtain ⟨⟨S,ts⟩,laws⟩ := rows y Y ry rY onY
  refine bf_join (compare x U y Y T S rx rU pt ry rY onY tr ts).2
    (compare z V y Y R S rz rV onZ ry rY onY rt ts).2 flip same ?_
  rcases (laws S ts).1 with ⟨yes,_⟩|⟨no,_⟩
  · exact .inl yes
  exact .inr no

#print axioms bf_orbit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
