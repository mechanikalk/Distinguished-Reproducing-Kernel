import ThermalCutFactors
import ThermalFarTransfer

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- At the auxiliary exponent m=a+2b, the power U=P^m satisfies
    R*U=v² for the original two counts. A single near observation
    therefore gives both R<2v² and a starting diagonal below two. -/
theorem thermal_cut_near (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b)
    (na : ¬ SameRow Q a o) (nb : ¬ SameRow Q b o) (bn : IntrinsicSum Q b b n)
    (two : IntrinsicSum Q e e r) :
    ∃ x y q R S V H t E C J p v z d h, ¬ SameRow Q x o ∧
      WeightedStep Q e o K L a b x y q R S V ∧ ShellRow Q e o K L y H t E C J ∧
      Amplitude Q e o K x o p ∧ rpow_at Q e o p a v ∧ ro_positive Q e o v ∧
      am_mul Q e o v v z ∧ am_mul Q e o v E R ∧ am_mul Q e o v C S ∧
      ro_less Q e o e H ∧ K x x d ∧ ro_less Q e o d r ∧
      IntrinsicSum Q z z h ∧ ro_less Q e o R h := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨m,an⟩ := add a n
  have cm := count_add w ca (count_add w cb cb bn) an
  have nm : ro_less Q e o n m := ⟨a,⟨roc_nonnegative w ca,na⟩,an_swap w an⟩
  have pm := ro_rise w (roc_nonnegative w (count_add w cb cb bn))
    ⟨roc_nonnegative w ca,na⟩ (an_swap w an)
  have pe := ro_unit w
  have pr := ro_rise w pe.1 pe two
  obtain ⟨l,pl,rl,_⟩ := thermal_divide w pr pe
  have ll := ad_right w (an_group w) two am_one_left am_one_left rl
  obtain ⟨x,y,q,_,_,_,_,_,_,_,_,_,U,Z,nx,step,seen,px',power,uu,_,_,_,lz,lu,eh,_⟩ :=
    thermal_near_step w k' l' cm cb nb bn nm pl ⟨l,pl,ll⟩
  obtain ⟨i,j,d,c,b',H,t,E,C,J,p,u,U',rx,row,px,py,read,hb,tb,db,cb',pb,pu,_,_,_⟩ := step
  obtain ⟨pp,g,pg,gd⟩ := (thermal_amplitude w k' rx.2.2.1).2 p px
  obtain ⟨pp',_,pg',gd'⟩ := (thermal_amplitude w k' rx.2.2.1).2 _ px'
  have ed := thermal_above w k' nx rx.2.2.1
  have pd := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp pe) ed)
  have gg := (am_cancel w pd.2 (am_reverse w gd) (am_reverse w gd')).mpr am_refl
  have same := (rr_square_split w (am_move w pg am_refl am_refl gg) pg').resolve_right
    (fun hit => pp.2 (ro_proper w pp.1 pp'.1 hit).1)
  have eq := rpow_congr w pu power same am_refl
  have uu' := am_move w uu (am_rev eq) (am_rev eq) am_refl
  have lu' := ro_lt_rows w lu am_refl (am_rev eq)
  obtain ⟨v,rv,pa,_⟩ := rpow_total w pu.1 ca
  obtain ⟨R,ve,_⟩ := am_total w rv E
  obtain ⟨S,vc,_⟩ := am_total w rv C
  obtain ⟨V,vj,_⟩ := am_total w rv J
  obtain ⟨z,vv,_⟩ := am_total w rv v
  obtain ⟨h,zz⟩ := add z z
  have actual : WeightedStep Q e o K L a b x y q R S V :=
    ⟨i,j,d,c,b',H,t,E,C,J,p,u,v,rx,row,px,py,read,hb,tb,db,cb',pb,pa,ve,vc,vj⟩
  obtain ⟨ps,sr,_⟩ := thermal_cut_factors w k' l' nb bn nx actual
  have pR := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp ps) sr)
  obtain ⟨D',_,dm,_⟩ := rpow_total w db.1 cm
  have gz := (rpow_product w pg pu pu).mpr uu'
  have zd := (rpow_product w gd gz dm).mp (rpow_unit w cm)
  obtain ⟨k,rz,_⟩ := am_total w (ad_axis w rl) Z
  have er := (ro_dilate w pr rl rz).mp lz
  have dr := (ro_dilate w (ro_times w (rpow_positive w pp pu) (rpow_positive w pp pu) uu')
    zd (aq_comm w rz (ad_axis w zd))).mpr er
  obtain ⟨B,_,gb,_⟩ := rpow_total w (ad_axis w gd) cb
  have pn := rpow_add w pb pb bn ((rpow_product w pg pb pb).mp gb)
  have be := (rpow_product w gd gb db).mp (rpow_unit w cb)
  obtain ⟨L',vl,_⟩ := am_total w rv B
  have vu := am_move w vl am_refl am_refl (rpow_unique w (rpow_add w pa pn an vl) pu)
  have ru := aq_quad w vv (am_reverse w be) ve vu (am_one_right w (am_closed w vv rv))
  obtain ⟨L₁,uu''⟩ := add U' U'
  obtain ⟨A,ra,_⟩ := am_total w (ad_axis w ru) L₁
  have rh := am_move w ra am_refl am_refl ((an_group w).single (ag_distrib w uu'' ru ru ra) zz)
  exact ⟨x,y,q,R,S,V,H,t,E,C,J,p,v,z,d,h,nx,actual,row,px,pa,rpow_positive w pp pa,
    vv,ve,vc,ro_lt_rows w eh am_refl (hs_unique w seen.1 row.1),rx.2.2.1,thermal_le_lt w (thermal_power_base_le w ed dm pm.2) dr,zz,
    (ro_dilate w pR (am_one_right w (ad_axis w ru)) rh).mp
      (thermal_add_lt w lu' lu' ll uu'')⟩

#print axioms thermal_cut_near
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
