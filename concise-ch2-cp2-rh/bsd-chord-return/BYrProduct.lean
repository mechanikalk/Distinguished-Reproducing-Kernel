import BYqModel

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {A B a b c d e f g h i j k l m o q r t u v x y z ξ ρ σ : X}

/-- Read the change in the cubic divided difference at y in two ways.
    Moving from r to z gives (z−r)(y+r+z). On the three lines it gives
    (z−r)(m²−hg). Only z−r is cancelled. Repeats use a distinct third
    position or the actual tangent equation at the repeated point. -/
theorem byr_product (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (line : BCuChord Q e o A B x u y v z t m d)
    (left : BCuChord Q e o A B r ρ y v i j a c)
    (right : BCuChord Q e o A B r σ z t k l b q)
    (opp : IntrinsicSum Q ρ σ o) (nz : ¬ SameRow Q r z)
    (proper : ¬ SameRow Q y z ∨ ¬ SameRow Q x y)
    (nontriv : ¬ SameRow Q r y ∨ ¬ SameRow Q r i ∨
      ∃ h p, BCuQuot Q e o A r r h ∧ IntrinsicSum Q ρ ρ p ∧ am_mul Q e o a p h)
    (mh : IntrinsicSum Q m h a) (mg : IntrinsicSum Q m g b)
    (rX : IntrinsicSum Q r ξ x) : am_mul Q e o h g ξ := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨px,py,pz,rm,_,mx,my,mz,J,M₀,xy,Jz,mm⟩ := line
  obtain ⟨pr,_,pi',ra,_,ar,ay,ai,L,_,ry,Li,aa⟩ := left
  obtain ⟨_,_,_,rb,_,br,bz,_,_⟩ := right
  obtain ⟨η,rY⟩ := grp.reversible.onto r y
  obtain ⟨ζ,rZ⟩ := grp.reversible.onto r z
  have live : ¬ SameRow Q ζ o := fun zo => nz ((rc_add_zero w zo).mp rZ)
  have axis := zr_axis w (zr_sub w pz.1 pr.1 rZ)
  obtain ⟨β,vρ⟩ := plus v ρ
  obtain ⟨ν,vt⟩ := plus v t
  obtain ⟨R,formR,aβ⟩ : ∃ R, BCuQuot Q e o A y r R ∧ am_mul Q e o a β R := by
    obtain ⟨R,formR⟩ := bcu_quot w (zr_axis w py.1) (zr_axis w pr.1) A
    rcases hs_row_cases w y r with yr|ne
    · rcases nontriv.resolve_left (fun bad => bad (am_rev yr)) with ri|⟨s,p,form,ρρ,ap⟩
      · obtain ⟨_,yi⟩ := plus y i
        exact ⟨R,formR,bcu_quot_switch w hA hB py pi' (fun eq => ri (am_trans (am_rev yr) eq))
          ay ai ar pr.1 yi (an_swap w (az_rotate w ry yi Li)) aa formR vρ⟩
      have eq := bp_ordinate w (bcu_at_move w ay am_refl am_refl yr am_refl) ar
      have bp := grp.single ((ag_rows w eq am_refl am_refl).mp vρ) ρρ
      obtain ⟨d₁,l₁,b₁,c₁,rr,add,rl,ba,cA⟩ := form
      exact ⟨s,⟨d₁,l₁,b₁,c₁,am_move w rr (am_rev yr) (am_rev yr) am_refl,
        (ag_rows w yr am_refl am_refl).mpr add,rl,ba,cA⟩,
        am_move w ap am_refl (am_rev bp) am_refl⟩
    exact ⟨R,formR,(bcu_quot_test w hA hB py pr.1 pr.2.1 ay ar formR vρ).1 ne pr⟩
  obtain ⟨N,formZ⟩ := bcu_quot w (zr_axis w py.1) (zr_axis w pz.1) A
  have mν : am_mul Q e o m ν N := by
    rcases proper with yz|ne
    · exact (bcu_quot_test w hA hB py pz.1 pz.2.1 my mz formZ vt).1 yz pz
    exact bcu_quot_switch w hA hB py px (fun eq => ne (am_rev eq))
      my mx mz pz.1 (an_swap w xy) Jz mm formZ vt
  -- R + ζ S = N and S + ξ = m², where S = y + r + z.
  obtain ⟨S,Lz⟩ := plus L z
  obtain ⟨K,ZS,_⟩ := am_total w axis S
  have RK := bcu_quot_step w formR formZ (an_swap w ry) Lz rZ ZS
  have SX := bp_swap w (defect_assoc w (an_swap w ry) rX (an_swap w xy)) Jz Lz
  -- β = v + ρ = m η + g ζ and γ = t − ρ = m ζ + h η.
  obtain ⟨κ,yκ⟩ := grp.reversible.onto y z
  obtain ⟨χ,vχ⟩ := grp.reversible.onto v t
  obtain ⟨α,ρα⟩ := grp.reversible.onto ρ v
  obtain ⟨γ,ργ⟩ := grp.reversible.onto ρ t
  obtain ⟨δ,tρ⟩ := plus t ρ
  have mκ := bp_line_gap w my mz yκ vχ
  have aY := bp_line_gap w ar ay rY ρα
  have bZ := bp_line_gap w br bz rZ (an_swap w (ro_back w tρ opp))
  have ah := zr_axis w (zr_sub w ra rm mh)
  have am := zr_axis w rm
  obtain ⟨U,mY,_⟩ := am_total w am η
  obtain ⟨V,mZ,_⟩ := am_total w am ζ
  obtain ⟨H,hY,_⟩ := am_total w ah η
  obtain ⟨G,gZ,_⟩ := am_total w (zr_axis w (zr_sub w rb rm mg)) ζ
  have χU := ag_distrib w (az_difference w yκ rZ rY) mκ mY mZ
  have χβ := an_swap w (bp_sum w (an_swap w vρ) (an_swap w tρ) vχ)
  have UG := an_swap w (az_difference w (ad_right w grp mg mZ gZ bZ) χβ χU)
  have VH := defect_assoc w χU (ad_right w grp mh mY hY aY) (az_difference w vχ ργ ρα)
  -- R = m β + h β and N = m β + m γ, so K + h β = m γ.
  obtain ⟨_,mβ,_⟩ := am_total w am β
  obtain ⟨_,hβ,_⟩ := am_total w ah β
  obtain ⟨_,mγ,_⟩ := am_total w am γ
  have hR := ad_right w grp mh mβ hβ aβ
  have mN := ag_distrib w (defect_assoc w vρ ργ vt) mβ mγ mν
  have change := az_difference w RK mN hR
  -- Cancel the common term h(m η) = m(h η), then the live ζ.
  obtain ⟨_,hU,_⟩ := am_total w ah U
  obtain ⟨_,hG,_⟩ := am_total w ah G
  obtain ⟨_,mV,_⟩ := am_total w am V
  have hsum := ag_distrib w UG hU hG hβ
  have msum := ag_distrib w VH mV (packet_commute w hY mY hU) mγ
  have balance := az_difference w (an_swap w change) (an_swap w msum) hsum
  obtain ⟨_,ZX,_⟩ := am_total w axis ξ
  have other := ag_distrib w SX ZS ZX (aq_comm w (am_compose w mm mZ mV) axis)
  obtain ⟨_,hg,_⟩ := am_total w ah g
  have Zhg := packet_commute w hg (aq_comm w gZ axis) hG
  exact am_move w hg am_refl am_refl
    ((am_cancel w live Zhg ZX).mpr (grp.cancel balance other am_refl))

#print axioms byr_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
