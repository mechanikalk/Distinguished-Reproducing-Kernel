import HVFound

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


variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {N : (X × (α → X)) × (X × (α → X))} {h : X}

/-- Gram rank one in the family seen from N. There is a live diagonal.
    Every two rows have zero minor against any two retained columns.
    The test itself has no trace, prime, multiplicity or chosen basis. -/
def BSDRankOne (Q : X → X → Prop) (e o : X) {α : Type}
    (F : (α → X → Prop) → X → Prop) (R : (α → X) → (α → X) → Prop)
    (N : (X × (α → X)) × (X × (α → X))) (h : X) : Prop :=
  let kept := HMCore Q e o F R N
  let state := HMEigen Q e o F R kept h
  (∃ U V m, state U V ∧ HTPair Q e o F U U m ∧ ¬ SameRow Q m o) ∧
  ∀ U V Y Z B C, state U V → state Y Z → kept B → kept C →
    ∀ a b c d t, HTPair Q e o F U B a → HTPair Q e o F U C b →
      HTPair Q e o F Y B c → HTPair Q e o F Y C d →
        (am_mul Q e o a d t ↔ am_mul Q e o c b t)

theorem bsd_minor (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (seed : HOSpace Q e o F R N) :
    BSDRankOne Q e o F R N h ↔
      ∃ U V, HMEigen Q e o F R (HMCore Q e o F R N) h U V := by
  constructor
  · rintro ⟨⟨U,V,_,ev,_⟩,_⟩
    exact ⟨U,V,ev⟩
  rintro ⟨U,V,ev⟩
  obtain ⟨m,uu,live⟩ := ev.2.1
  refine ⟨⟨U,V,m,ev,uu,live⟩,?_⟩
  intro X₁ X₂ Y Z B C one two left right a b c d t xa xb yc yd
  obtain ⟨_,_,s,_,_,xn,yn,_,_,_,mul,_⟩ := hm_simple w idx seed one two
  have read := hm_propagate w idx (hm_full w idx one) (hm_full w idx two) xn yn mul
  have sa := left.2 s _ _ one.1.1.1 two.1.1.1 read _ _ xa yc
  have sb := right.2 s _ _ one.1.1.1 two.1.1.1 read _ _ xb yd
  have ra := ht_pair_axis w idx xa
  have rb := ht_pair_axis w idx xb
  constructor
  · exact fun ad => am_compose w (aq_comm w sa ra) sb ad
  intro cb
  have bc := aq_comm w cb rb
  exact aq_comm w (am_compose w (aq_comm w sb rb) sa bc) ra

#print axioms BSDRankOne
#print axioms bsd_minor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
