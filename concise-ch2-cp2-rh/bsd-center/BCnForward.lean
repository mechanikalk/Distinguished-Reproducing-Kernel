import BCnEnd
import BCnMean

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- Enlarge the clearing count, use both identities and cancel the
    enlargement. The given mean only needs divisibility through n. -/
theorem bcn_forward (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (thin : BOThin Q e o G) (zero : BCnZero Q e o G) : BCnAverage Q e o G := by
  intro m hm nm
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,two⟩ := plus e e
  have hi := rc_succ (count_one w) two
  have ni := ri_two_live w two
  obtain ⟨p,hp,four⟩ := cd_mul w hi hi
  obtain ⟨k,hk,im⟩ := cd_mul w hi hm
  obtain ⟨K,hK,pk⟩ := cd_mul w hp hk
  have nk := aq_live w im ni nm
  obtain ⟨B,hB,bound⟩ := thin k hk nk
  obtain ⟨D,hD,small⟩ := zero K hK (aq_live w pk (aq_live w four ni ni) nk)
  obtain ⟨A,hA,after⟩ := bb_middle_after w hB hD
  refine ⟨A,hA,?_⟩
  intro n L F X Y hn nz An hL nL _ mean mF Ln
  obtain ⟨Bn,Dn,_⟩ := after n An
  obtain ⟨Q₁,_,hQ,nQ,covered,_⟩ := bcn_mass w data hn
  obtain ⟨l,hl,ql⟩ := cd_mul w hQ hL
  obtain ⟨a,qa,_⟩ := am_total w (cd_axis w hQ) F
  obtain ⟨hF,read⟩ := bcn_enlarge w data hn hL hQ ql mean qa
  have cover := bcn_enlarge_cover w hQ hL ql covered
  obtain ⟨s,mass⟩ := bcn_mass_read w data hn cover
  obtain ⟨b,nb⟩ := plus n e
  obtain ⟨c,bc⟩ := plus b e
  have hb := rc_succ hn nb
  have hc := rc_succ hb bc
  obtain ⟨t,ss⟩ := plus s s
  obtain ⟨u,bt,_⟩ := am_total w (cd_axis w hb) t
  obtain ⟨v,ca,_⟩ := am_total w (cd_axis w hc) a
  obtain ⟨y,cu,_⟩ := am_total w (cd_axis w hc) u
  obtain ⟨x,total⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hn
  obtain ⟨z,lx,_⟩ := am_total w (cd_axis w hl) x
  have yz := bcn_mean w data hn nz hl mass read total nb bc ss bt ca cu lx
  obtain ⟨U,ku,_⟩ := am_total w (cd_axis w hk) u
  obtain ⟨V,Ks,_⟩ := am_total w (cd_axis w hK) s
  obtain ⟨r,_,ln⟩ := cd_mul w hl hn
  have lead := bcn_lead w two four hn nz nb hl hk pk (bcn_whole w data mass) ss bt ku Ks ln
    (small n l s V hn nz Dn hl (aq_live w ql nQ nL) cover mass Ks)
  obtain ⟨g,kx,_⟩ := am_total w (cd_axis w hk) x
  obtain ⟨S,_,nn⟩ := cd_mul w hn hn
  obtain ⟨P,ma,_⟩ := am_total w (cd_axis w hm) a
  exact be_drop w hQ nQ (count_mul w hL hn Ln) (whole_mul w (.inl hm) hF mF)
    (packet_commute w mF qa ma) (bhc_assoc w ql Ln ln)
    (bcn_end w hn hl nb bc two hm im (whole_mul w (.inl hQ) hF qa) ma ca cu lx yz
      nn ln ku kx lead (bound n x g S hn nz Bn total kx nn))

#print axioms bcn_forward
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
