import BYoChord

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- An eventual fixed multiple of the square suffices for cancellation
    of the first scan at the scale n times its root. For each requested
    precision, lengthen the chord by a fixed factor before choosing n. -/
theorem byo_slope (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (chord : BWnChord Q e o G) (hk : rc_count Q e o k)
    (cap : BEAfter Q e o G e k) : BWnSlope Q e o G := by
  intro m hm nm
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨b,hb,late⟩ := cap
  obtain ⟨a₀,kk⟩ := plus k k
  obtain ⟨d,kd⟩ := plus a₀ e
  have hd := rc_succ (count_add w hk hk kk) kd
  have nd := roc_live w (count_add w hk hk kk) kd
  obtain ⟨p,hp,np,price⟩ := bop_price w
  obtain ⟨q,hq,pp⟩ := cd_mul w hp hp
  have nq := aq_live w pp np np
  obtain ⟨u₀,hu₀,dq⟩ := cd_mul w hd hq
  have nu₀ := aq_live w dq nd nq
  obtain ⟨c,hc,cm⟩ := cd_mul w hu₀ hm
  have nc := aq_live w cm nu₀ nm
  obtain ⟨p₀,two⟩ := plus e e
  obtain ⟨q₀,hq₀,cc⟩ := cd_mul w hc hc
  obtain ⟨s₀,hs₀,qp⟩ := cd_mul w hq₀ (rc_succ (count_one w) two)
  have ns₀ := aq_live w qp (aq_live w cc nc nc) (ri_two_live w two)
  obtain ⟨k₀,hk₀,err⟩ := chord s₀ hs₀ ns₀
  obtain ⟨A,hA,above⟩ := bb_middle_after w hc hk₀
  obtain ⟨B,hB,AA⟩ := cd_mul w hA hA
  obtain ⟨E,hE,after⟩ := bb_middle_after w hb hB
  refine ⟨E,hE,?_⟩
  intro n r a x y hn nn En root scan ma ny
  obtain ⟨bn,Bn,_⟩ := after n En
  obtain ⟨bound,kr,_⟩ := above r (root.2.2 A B hA AA Bn)
  have er := root.2.2 e e (count_one w) am_one_left (be_pos w hn nn)
  have nr : ¬ SameRow Q r o := by
    obtain ⟨v,hv,ev⟩ := er
    exact roc_live w hv (an_swap w ev)
  obtain ⟨i,rr,fit⟩ := root.2.1
  obtain ⟨j,rj⟩ := plus r e
  have hj := rc_succ root.1 rj
  obtain ⟨s,hs,jj⟩ := cd_mul w hj hj
  obtain ⟨u,_,pr⟩ := cd_mul w hp (count_mul w root.1 root.1 rr)
  obtain ⟨a₁,ra⟩ := plus r r
  obtain ⟨f₁,g₁,h₁,ss,ff,gs,hu⟩ := price r j s i u root.1 hj
    ⟨a₁,ra,bds_harmonic_add w (bo_inside w) er rj ra⟩ jj rr pr
  have nu := within_trans w (bwn_next w hn root rj jj)
    (within_trans w (show Within Q e o s h₁ from ⟨g₁,
      count_add w (count_add w hs hs ss) (count_add w hs hs ss) ff,an_swap w gs⟩) hu)
  obtain ⟨l,hl,cr⟩ := cd_mul w hc root.1
  have kl := within_trans w kr (be_mono w root.1 (be_pos w hc nc)
    (am_one_right w (cd_axis w root.1)) (aq_comm w cr (cd_axis w root.1)))
  have ln := within_trans w (be_mono w root.1 bound (aq_comm w cr (cd_axis w root.1)) rr) fit
  obtain ⟨t,nt⟩ := plus n l
  have ht := count_add w hn hl nt
  obtain ⟨z,hz,tt⟩ := cd_mul w ht ht
  obtain ⟨v,hv,nv⟩ := cd_mul w hn hn
  obtain ⟨g,_,pv⟩ := cd_mul w hp hv
  obtain ⟨b₁,nb⟩ := plus n n
  obtain ⟨z₁,z₂,z₃,zz,zz',zz'',zg⟩ := price n t z v g hn ht
    ⟨b₁,nb,bds_harmonic_add w (bo_inside w) ln nt nb⟩ tt nv pv
  have zg' := within_trans w (show Within Q e o z z₃ from ⟨z₂,
    count_add w (count_add w hz hz zz) (count_add w hz hz zz) zz',an_swap w zz''⟩) zg
  obtain ⟨h,ha,ur⟩ := cd_mul w hu₀ root.1
  have hy := count_mul w hn root.1 ny
  obtain ⟨Y,_,hy'⟩ := cd_mul w ha hy
  obtain ⟨X₁,hx,_⟩ := am_total w (cd_axis w ha) x
  obtain ⟨x₁,rx,_⟩ := am_total w (cd_axis w root.1) x
  obtain ⟨y₁,ry,_⟩ := am_total w (cd_axis w root.1) a
  have la := am_compose w cr ry
    (am_compose w cm (packet_commute w ry ma rx) (bhc_assoc w ur rx hx))
  obtain ⟨Z,_,dz⟩ := cd_mul w hd hz
  have box := byo_chord w data hk kk kd late hc cc two qp ns₀ hn nn bn root bound cr nt scan la tt dz
    (fun v g u s x m f' left right => err n l t l t a v g X₁ u s x m f' hn hl kl nt hl
      (bo_inside w) nt scan left right la)
  obtain ⟨I,hI,nI⟩ := cd_mul w hn (count_mul w root.1 root.1 rr)
  obtain ⟨J,_,pI⟩ := cd_mul w hp hI
  obtain ⟨U,_,qI⟩ := cd_mul w hq hI
  have vJ := be_mono w hn nu nv (packet_commute w pr nI pI)
  have gU := be_mono w hp vJ pv (bhc_assoc w pp pI qI)
  have uI := bhc_assoc w ur (packet_commute w ny rr nI) hy'
  have ZY := be_mono w hd (within_trans w zg' gU) dz (bhc_assoc w dq qI uI)
  exact be_drop w ha (aq_live w ur nu₀ nr) hy
    (whole_mul w (.inl hm) (bo_signed w data scan) ma) hx hy' (be_extent w ZY box)

#print axioms byo_slope
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
