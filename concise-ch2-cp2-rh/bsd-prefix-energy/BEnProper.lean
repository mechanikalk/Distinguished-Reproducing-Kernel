import BEnNodes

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {E₀ : X → Prop}

/-- A strict subfamily of the prescribed final span can already supply
    any finite number of marks away from a prescribed finite list. -/
theorem ben_lower (w : rw_marked Q e o f M D P) (reach : BInReach Q e o A B q t)
    (chain : BUChain Q e o A B j C) (nj : ¬ SameRow Q j o)
    (list : BCuList Q e o A B b S) :
    ∃ H U x, BUChain Q e o A B j H ∧ BUClosed Q e o A B H ∧ (∀ u, H u → C u) ∧ C x ∧ ¬ H x ∧
      BCuList Q e o A B b U ∧ (∀ a c, U a c → H a) ∧
      ∀ a c, S a c → BCuFresh Q U a c := by
  refine (chain (fun i J => BUChain Q e o A B i J ∧ (¬ SameRow Q i o →
    ∃ H U x, BUChain Q e o A B i H ∧ BUClosed Q e o A B H ∧ (∀ u, H u → J u) ∧ J x ∧ ¬ H x ∧
      BCuList Q e o A B b U ∧ (∀ a c, U a c → H a) ∧
      ∀ a c, S a c → BCuFresh Q U a c)) ?_ ?_).2 nj
  · exact fun _ io => ⟨bu_begin io,fun no => (no io).elim⟩
  rintro _ _ J x ⟨prev,_⟩ ij pt free
  refine ⟨bu_more prev ij pt free,?_⟩
  intro _
  have old := (bu_closed w prev).2
  obtain ⟨z,xz,no,miss⟩ := free.2 x bu_seed free.1
  have pz := (bu_span w old pt).1 z xz
  obtain ⟨U,marks,⟨_,_,_,_,inside⟩,away⟩ := bsg_avoid w reach old (bsg_length list)
    list pz (bu_replace free xz no)
  exact ⟨_,U,x,bu_more prev ij pz (bu_replace free xz no),bu_span w old pz,fun _ => bu_nested xz,bu_seed,miss,marks,
    fun _ _ h => (inside _ _ h).1,away⟩

/-- A list contained in a closed family missing even one required
    position cannot be the prescribed span's cube at any depth. -/
theorem ben_exclude (w : rw_marked Q e o f M D P)
    (closed : BUClosed Q e o A B H') (cx : C x) (miss : ¬ H' x)
    (inside : ∀ a c, U a c → H' a) :
    ∀ k V, ¬ BCuCorners Q e o A B k C V U := by
  intro k V corners
  have sub := (bcu_inside w corners).1
  exact miss ((bhs_span (bce_trial (bcu_pick corners)) x).mp cx H' closed
    (fun a c hit => inside a c (sub a c hit)))

/-- Transfer equality of the remaining point counts to the local
    test. The table and all of its readings stay fixed. -/
theorem ben_transfer (w : rw_marked Q e o f M D P)
    (same : ∀ N, BVTally Q e o A B p R N → BVTally Q e o A B p U N)
    (test : BEnMatch Q e o A B q R T p) : BEnMatch Q e o A B q U T p := by
  obtain ⟨t,k,l,m,c,r,x,u,y,N,read,qk,pow,pp,left,jump,ep,uk,cl,nx⟩ := test
  obtain ⟨d,cd⟩ := (an_group w).reversible.toProbeSum.total c e
  obtain ⟨m',c',r',sq,right,ce⟩ := same d ⟨m,c,r,pp,left,cd⟩
  exact ⟨t,k,l,m',c',r',x,u,y,N,read,qk,pow,sq,right,jump,ep,uk,
    (ag_rows w (rc_injective w cd ce am_refl) am_refl am_refl).mp cl,nx⟩

#print axioms ben_lower
#print axioms ben_exclude
#print axioms ben_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
