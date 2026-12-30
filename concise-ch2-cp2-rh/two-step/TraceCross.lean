import ThermalThree

/-! Detecting compact cross entries from the absence of singleton outputs. -/

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f k m n p u v : X}

/-- Keep the first vector and its pairing while moving the second vector
to the strictly larger sphere. A zero pairing includes a possible zero
second vector. In that case use a perpendicular vector on the first sphere. -/
theorem thermal_trace_lift (w : rw_marked Q e o f M D P) (ee : Q e e)
    (uu : ap_value Q e o u u m) (vv : ap_value Q e o v v n)
    (uv : ap_value Q e o u v p) (lt : ro_less Q e o n m) :
    ∃ t, ap_value Q e o t t m ∧ ap_value Q e o u t p := by
  have pm : ro_positive Q e o m := by
    obtain ⟨d,pd,nd⟩ := lt
    exact ro_rise w (ro_diag w vv) pd nd
  rcases ro_cases w p with po|np
  · obtain ⟨t,⟨_,_,tt,ut⟩,_⟩ := frame_complete w uu pm.2
    exact ⟨t,tt,ap_compat w ut am_refl am_refl (am_rev po)⟩
  obtain ⟨q,_,pq,qp,_⟩ := am_star_total w uv.1
  obtain ⟨a,prod,_⟩ := am_total w uv.1 q
  obtain ⟨b,mn,_⟩ := am_total w uu.1 n
  obtain ⟨c,mm,_⟩ := am_total w uu.1 m
  have pp := hs_pair_product w qp prod
  have bound : RadialLe Q e o a b := (rm_cauchy w uu vv uv (ap_swap w uv pq) mn prod).1
  exact thermal_pair_interpolate w ee uu pp (fun z => np ((ah_anisotropic w pp).mp z))
    uv.1 (thermal_le_lt w bound ((ro_dilate w pm mn mm).mp lt)) mm

/-- Every partner cell from a collection of inputs already occurs over
one of those inputs alone. The original order of the pairing is preserved. -/
theorem thermal_partner_singleton (w : rw_marked Q e o f M D P) (ee : Q e e)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) {U : X → Prop}
    (mu : MatchedRows Q e o K L U u) (mv : MatchedRows Q e o K L U v) (hit : L u v k) :
    ∃ x, U x ∧ ∀ V : X → Prop, V x → PairedOutputs Q e o K L V k := by
  obtain ⟨⟨m,uu,me⟩,x,i,ux,xi,ui⟩ := mu
  obtain ⟨⟨n,vv,ne⟩,y,j,uy,yj,vj⟩ := mv
  obtain ⟨p,b,c,uv,rest⟩ := (lp _ _ _).mp hit
  have sphere : ∀ {r h a d s t}, ap_value Q e o r r h → ro_less Q e o h e →
      K a a d → L r r d → ap_value Q e o s s h → ap_value Q e o t t h →
      ap_value Q e o s t p → ∀ V : X → Prop, V a → PairedOutputs Q e o K L V k := by
    intro r h a d s t rr he ad rd ss tt st V va
    obtain ⟨l,g,j,diag,tail⟩ := (lp _ _ _).mp rd
    have matched : ∀ {z}, ap_value Q e o z z h → MatchedRows Q e o K L V z := by
      intro z zz
      exact ⟨⟨h,zz,he⟩,a,d,va,ad,(lp _ _ _).mpr
        ⟨l,g,j,ap_compat w zz am_refl am_refl (ap_unique w rr diag),tail⟩⟩
    exact .inr ⟨s,t,matched ss,matched tt,(lp _ _ _).mpr ⟨p,b,c,st,rest⟩⟩
  rcases ro_total w (ro_self w (ro_diag w uu)) (ro_self w (ro_diag w vv)) with eq|mn|nm
  · exact ⟨y,uy,sphere vv ne yj vj (ap_compat w uu am_refl am_refl eq) vv uv⟩
  · obtain ⟨q,_,pq,qp,_⟩ := am_star_total w uv.1
    obtain ⟨t,tt,vt⟩ := thermal_trace_lift w ee vv uu (ap_swap w uv pq) mn
    exact ⟨y,uy,sphere vv ne yj vj tt vv (ap_swap w vt qp)⟩
  obtain ⟨t,tt,ut⟩ := thermal_trace_lift w ee uu vv uv nm
  exact ⟨x,ux,sphere uu me xi ui uu tt ut⟩

/-- For any retained label absent from all singleton fibers, the trace
records exactly the two orders of the compact cross entry. -/
theorem thermal_trace_cross (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) {H : X → Prop}
    (hk : H k) (absent : ∀ a, ¬ thermal_rebuild_trace (PairedOutputs Q e o K L) H a a k) :
    ∀ x y, thermal_rebuild_trace (PairedOutputs Q e o K L) H x y k ↔ K x y k ∨ K y x k := by
  have noDiag : ∀ a, ¬ K a a k :=
    fun a hit => absent a ⟨hk,fun _ ua _ => .inl ⟨a,a,ua,ua,hit⟩⟩
  intro x y
  constructor
  · intro out
    rcases out.2 (fun t => SameRow Q t x ∨ SameRow Q t y) (.inl am_refl) (.inr am_refl)
        with ⟨u,v,hu,hv,h⟩|⟨u,v,mu,mv,h⟩
    · have send : ∀ {r s}, SameRow Q u r → SameRow Q v s → K r s k :=
        fun hr hs => (kc _ _ _).mpr ((ac_move w hr hs am_refl).1 ((kc _ _ _).mp h))
      rcases hu with ux|uy <;> rcases hv with vx|vy
      · exact False.elim (noDiag x (send ux vx))
      · exact .inl (send ux vy)
      · exact .inr (send uy vx)
      exact False.elim (noDiag y (send uy vy))
    obtain ⟨a,_,alone⟩ := thermal_partner_singleton w ee lp mu mv h
    exact False.elim (absent a ⟨hk,fun V va _ => alone V va⟩)
  rintro (xy|yx)
  · exact ⟨hk,fun _ ux uy => .inl ⟨x,y,ux,uy,xy⟩⟩
  exact ⟨hk,fun _ ux uy => .inl ⟨y,x,uy,ux,yx⟩⟩

#print axioms thermal_trace_cross

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
