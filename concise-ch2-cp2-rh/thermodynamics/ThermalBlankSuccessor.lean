import ThermalBlankMinimum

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

/-- One single blank forces a new diagonal and a strictly smaller
    contact quadrance. Both single diagonal reports and the entire
    collection give that reading. Neither diagonal keeps any old row. -/
theorem thermal_blank_successor (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r)
    {E' : X → Prop} (one : SingleBlank Q e o L E' q) :
    let W' := RetainedRows Q e o K L E'
    ∃ x m d n u p c t y, RadiusPeak Q e o E' x m ∧
      K x x d ∧ MatchedRows Q e o K L E' y ∧ L y y d ∧
      RadiusPeak Q e o W' d n ∧ ro_less Q e o m n ∧
      (∀ a, E' a → ¬ SameRow Q d a) ∧
      NearestContact Q e o W' u p ∧ Q d u ∧
      hs_cube Q e o q u ∧ am_mul Q e o u u p ∧ IntrinsicSum Q e p c ∧
      am_mul Q e o c t p ∧ RadialCell Q e o c t p ∧ ro_positive Q e o t ∧ ro_less Q e o t q ∧
      SingleBlank Q e o L W' t ∧ SingleBlank Q e o L (K x x) t ∧
      SingleBlank Q e o L (L y y) t ∧
      (∀ a, E' a → ¬ K x x a) ∧
      (∀ a, E' a → ¬ L y y a) ∧
      (∀ b, SingleBlank Q e o L W' b ↔ am_mul Q e o c b p) ∧
      ∀ V' : X → Prop, (∀ a, V' a → W' a) →
        (∀ b z, BlankOn Q e o L V' b z → SameRow Q t b ∨ ro_less Q e o t b) ∧
        (SingleBlank Q e o L V' t ↔ ∃ a, V' a ∧ SameRow Q a d) ∧
        ((∃ a, V' a ∧ SameRow Q a d) → ∀ b, SingleBlank Q e o L V' b ↔ SameRow Q b t) := by
  intro W'
  obtain ⟨x,m,a,h,b,old,top,pm,ma,em,hq,pq,_⟩ := thermal_single_read w ee kc lp two one
  obtain ⟨d,n,u,p,xd,peak,dd,_,_,_,du,uu,np,pp,hit,blank,near,unique,touch⟩ :=
    thermal_contact_step w ee kc lp top (V' := W') (fun _ => Iff.rfl)
  obtain ⟨y,matchY,ly⟩ := thermal_matched_row w kc lp top.1 xd
  obtain ⟨d',n',_,_,xd',_,_,_,_,dd',mn',_,_,newRow,_⟩ := thermal_retained_peak w kc lp top
  have eq := (compact_entries w kc).2.1 x x d' d xd' xd
  have mn := ro_lt_rows w mn' am_refl (am_congr w dd' dd eq eq)
  have fresh : ∀ z, E' z → ¬ SameRow Q d z :=
    fun z ez dz => newRow z ez (am_trans eq dz)
  obtain ⟨i,hi,di⟩ := (hs_compact w).mp ((kc _ _ _).mp xd)
  have ih := (an_group w).single ((shell_equations (m:=o) w top.2.1).1.mp hi) em
  have cube := thermal_inverse_cube w (am_move w hq (am_rev ih) am_refl am_refl) di du
  obtain ⟨c,ep⟩ := (an_group w).reversible.toProbeSum.total e p
  obtain ⟨t,j,read⟩ := radial_exists (x:=u) (sign:=true) w
    (fun cell => (compact_positive w cell).2 am_refl)
  have next : RadialCell Q e o c t p :=
    ⟨u,j,(shell_equations (m:=o) w near.2.1).1.mpr ep,near.2.1,read⟩
  have tq := (thermal_cell_order w next old).1.mp (thermal_contact_order w pm mn ma np)
  obtain ⟨pc,nt,_,_,ct,_⟩ := thermal_cell_read w next
  have pt : ro_positive Q e o t := ⟨nt,fun zero => pp.2 ((am_zero w ct).mpr (.inr zero))⟩
  have bu : BlankOn Q e o L W' t u := ⟨⟨j,read⟩,d,peak.1,blank⟩
  have single : SingleBlank Q e o L W' t := by
    refine ⟨u,bu,?_⟩
    rintro z ⟨obs,l,wl,lz⟩
    have lz' := ((thermal_contact_cell w ee kc lp).2 l z).1.mp lz
    exact (unique z p ⟨⟨l,wl,lz'⟩,thermal_blank_point w next obs,near.2.2⟩).1
  have restrictW := thermal_single_restrict w ee kc lp two single bu touch
  have subK : ∀ a, K x x a → W' a := fun a ka => .inr (.inl ⟨x,x,top.1,top.1,ka⟩)
  have subL : ∀ a, L y y a → W' a := fun a la => .inr (.inr ⟨y,y,matchY,matchY,la⟩)
  have all := (restrictW W' (fun _ hz => hz)).2 ⟨d,peak.1,am_refl⟩
  refine ⟨x,m,d,n,u,p,c,t,y,top,xd,matchY,ly,peak,mn,fresh,near,hit,cube,uu,ep,ct,next,pt,tq,single,
    (restrictW _ subK).1.mpr ⟨d,xd,am_refl⟩,(restrictW _ subL).1.mpr ⟨d,ly,am_refl⟩,
    fun z ez kz => fresh z ez ((compact_entries w kc).2.1 x x d z xd kz),
    fun z ez lz => fresh z ez ((partner_entries w lp).2.1 y y d z ly lz),?_,?_⟩
  · intro z
    exact (all z).trans ⟨fun zt => am_move w ct am_refl (am_rev zt) am_refl,
      fun cz => (am_cancel w pc.2 cz ct).mpr am_refl⟩
  intro V' sub
  exact ⟨fun _ _ => thermal_blank_minimum w ee kc lp near next sub,restrictW V' sub⟩

#print axioms thermal_blank_successor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
