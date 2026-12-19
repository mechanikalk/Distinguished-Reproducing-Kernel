import HVStep

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f p n z x h : X} {U : X → X}

/-- Keep the input name at the measured place. Clearing any supplied
    prefix in the two edge equations adds the scaled source to the
    incoming reading of the same norm step. -/
theorem hv_cell (w : rw_marked Q e o f M D P)
    (pn : NormAt Q e o p n) (np : ¬ SameRow Q p o)
    (rz : Aligned Q e z) (rx : Aligned Q e x) (rh : Aligned Q e h)
    (rU : Aligned Q e (U e)) :
    ∃ y j φ ρ, HRSide Q e o (fun i => False ∨ i = e) (HKOne Q e o) (HKCell Q e o p)
      z U x h y j φ ρ ∧ φ e = x ∧
      ∀ q b a X₀ H Y J, am_mul Q e o p q b → am_mul Q e o q (U e) a →
        am_mul Q e o q x X₀ → am_mul Q e o q h H → am_mul Q e o b y Y →
        am_mul Q e o b j J → ∃ r, IntrinsicSum Q H a r ∧ NormStep Q e o z n X₀ r Y J := by
  obtain ⟨r,pr,mult⟩ := pn
  have rp := ad_axis w mult
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨u,zx,_⟩ := am_total w rz x
  obtain ⟨v,hu⟩ := plus h u
  obtain ⟨c,add⟩ := plus v (U e)
  have rc := an_sum_axis w (an_sum_axis w rh (am_closed w zx rx) hu) rU add
  obtain ⟨j,jp⟩ := ap_divide w rp rc np
  have pj := aq_comm w jp rp
  have rj := ad_axis w jp
  obtain ⟨d,rd,_⟩ := am_total w (am_star_axis w (am_star_rev w pr)) x
  obtain ⟨y,dj⟩ := plus d j
  refine ⟨y,j,fun _ => x,fun _ => j,⟨rx,rh,an_sum_axis w (am_closed w rd rx) rj dj,rj,
    ⟨am_refl,r,d,pr,rd,dj⟩,fun _ _ => rx,?_⟩,rfl,?_⟩
  · rintro ξ η ψ σ ⟨test,k,t,pk,kξ,endTest⟩
    have zero := grp.reversible.toProbeSum.zero (ra_origin w)
    obtain ⟨a,jσ,_⟩ := ap_total w j (σ e)
    obtain ⟨m,xξ,_⟩ := ap_total w x ξ
    obtain ⟨b,zm,_⟩ := am_total w rz m
    obtain ⟨l,Uξ,_⟩ := ap_total w (U e) ξ
    obtain ⟨s,hξ,_⟩ := ap_total w h ξ
    obtain ⟨i,sb⟩ := plus s b
    obtain ⟨q,il⟩ := plus i l
    obtain ⟨g,qa⟩ := plus q a
    have vξ := ap_add w hξ (ap_linear w xξ zx zm) hu sb
    have cξ := ap_add w vξ Uξ add il
    have jt := (adjoint_pairing w pk pj kξ).mp cξ
    obtain ⟨w',ab⟩ := plus a b
    obtain ⟨y',wl⟩ := plus w' l
    obtain ⟨k',al⟩ := plus a l
    have bk := az_rotate w (an_swap w ab) al wl
    have ik := az_rotate w il (an_swap w al) qa
    exact ⟨y',s,g,⟨a,m,b,l,w',⟨o,a,rfl,jσ,(zero a).1⟩,
      ⟨o,m,rfl,ap_compat w xξ am_refl (am_rev test) am_refl,(zero m).1⟩,zm,
      ⟨o,l,rfl,ap_compat w Uξ am_refl (am_rev test) am_refl,(zero l).1⟩,ab,wl⟩,
      hξ,ah_add_right w jt jσ endTest qa,az_rotate w sb bk ik⟩
  intro q b a X₀ H Y J pq qU qx qh by' bj
  have rq := ad_axis w qx
  have qp := aq_comm w pq rq
  obtain ⟨k,pd,_⟩ := am_total w rp d
  obtain ⟨s,qu,_⟩ := am_total w rq u
  obtain ⟨l,qk,_⟩ := am_total w rq k
  obtain ⟨_,qc,_⟩ := am_total w rq c
  have qJ := am_move w qc am_refl am_refl (am_rev (am_assoc w qp pj bj qc))
  obtain ⟨t,hU⟩ := plus h (U e)
  obtain ⟨R,qt,_⟩ := am_total w rq t
  have tu := an_swap w (az_rotate w (an_swap w hu) hU add)
  exact ⟨R,ag_distrib w hU qh qU qt,s,l,packet_commute w qx zx qu,ag_distrib w tu qt qu qJ,
    packet_commute w qx (am_compose w mult rd pd) qk,
    ag_distrib w dj (am_compose w qp pd qk) bj by'⟩

variable {x' h' : X}

/-- Use the actual input of the first trial as the source of the
    second. Both scaled equations then refer to the same first input. -/
theorem hv_cells (w : rw_marked Q e o f M D P)
    (pn : NormAt Q e o p n) (np : ¬ SameRow Q p o)
    (rz : Aligned Q e z) (rx : Aligned Q e x) (rh : Aligned Q e h)
    (rx' : Aligned Q e x') (rh' : Aligned Q e h') :
    ∃ y j y' j' φ ρ ψ σ,
      HRSide Q e o (fun i => False ∨ i = e) (HKOne Q e o) (HKCell Q e o p)
        z (fun _ => o) x h y j φ ρ ∧
      HRSide Q e o (fun i => False ∨ i = e) (HKOne Q e o) (HKCell Q e o p)
        z φ x' h' y' j' ψ σ ∧
      ∀ q b a c a' c' t l t' l', am_mul Q e o p q b → am_mul Q e o q x a →
        am_mul Q e o q h c → am_mul Q e o q x' a' → am_mul Q e o q h' c' →
        am_mul Q e o b y t → am_mul Q e o b j l → am_mul Q e o b y' t' →
        am_mul Q e o b j' l' → HVStep Q e o z n a c a' c' t l t' l' := by
  obtain ⟨y,j,φ,ρ,base,rfl,one⟩ := hv_cell (U:=fun _ => o) w pn np rz rx rh (am_null w)
  obtain ⟨y',j',ψ,σ,change,_,two⟩ := hv_cell (U:=φ) w pn np rz rx' rh' rx
  refine ⟨y,j,y',j',φ,ρ,ψ,σ,base,change,?_⟩
  intro q b a c a' c' t l t' l' pq qx qh qx' qh' out₀ bj out₁ bj'
  obtain ⟨r,cr,d,g,za,rd,na,gl⟩ := one q b o a c t l pq
    (am_zero_right w (ad_axis w qx)) qx qh out₀ bj
  have cd := (ag_rows w ((rc_add_zero w am_refl).mp cr) am_refl am_refl).mpr rd
  exact ⟨⟨d,g,za,cd,na,gl⟩,two q b a a' c' t' l' pq qx qx' qh' out₁ bj'⟩

#print axioms hv_cell
#print axioms hv_cells
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
