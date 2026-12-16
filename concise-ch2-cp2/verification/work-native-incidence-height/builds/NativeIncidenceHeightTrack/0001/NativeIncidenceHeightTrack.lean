import NativeIncidenceHeightReader

/-! Synchronize the two paths using the incidence bound. The second path identifies the first output uniquely. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times Corner Grid)
open PencilMoves (zero_axis)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n j l d : X}
variable {M N D T S : X → X → Prop}

variable {h : X}

theorem OrbitSource.height_shift (s : OrbitSource K e f o) (x y b : X) :
    HeightFactor K e x y b ↔ ShiftEntry (Links K) e f o x y b :=
  (s.height_factor x y b).trans (joint_entry s.site.2.2 s.site.1 x y b)

theorem OrbitSource.height_unit (s : OrbitSource K e f o) (h : X) :
    HeightFactor K e e e h ↔ Plus (Links K) e f e e h := by
  have p := s.site.2.2
  have pair := (axis_pairing p s.site.1.2.2.1 e e e).mpr (p.unit_pair (.inl rfl))
  have add := p.incidence.projective_plus p.moves e e h
  constructor
  · rintro ⟨a,m,v,r⟩
    have eq := p.axis_unique m.1 (show Radial (Links K) e e from .inl rfl)
      (axis_unit p.unit p.origin s.site.1.2.2.1 m)
    exact add.mp ⟨.inl rfl,.inl rfl,v,eq ▸ r⟩
  exact fun sum => ⟨e,pair,(add.mpr sum).2.2⟩

theorem OrbitSource.height_track (s : OrbitSource K e f o)
    (a : HeightFactor K e x y b) (d : HeightFactor K e e e h) (u : HeightAt K e o x y z)
    (v : HeightAt K e o e e t) : PanelTrack (Links K) e f o b h z t := by
  have p := s.site.2.2
  obtain ⟨_,ab,i⟩ := u
  obtain ⟨_,dh,j⟩ := v
  obtain rfl := entry_unique p ((s.height_shift _ _ _).mp ab) ((s.height_shift _ _ _).mp a)
  obtain rfl := entry_unique p ((s.height_shift _ _ _).mp dh) ((s.height_shift _ _ _).mp d)
  obtain ⟨_,_,rb,_⟩ := a
  obtain ⟨_,_,rh,_⟩ := d
  obtain ⟨_,m,n⟩ := (s.product_at_height rb).mp i
  obtain ⟨_,l,k⟩ := (s.product_at_height rh).mp j
  intro P init next
  exact next _ _ _ _ (next _ _ _ _ (next _ _ _ _ init
    ((panel_product p s.unsigned.2).mpr (p.unit_left rb))
    ((panel_product p s.unsigned.2).mpr (p.unit_left rh)))
    ((panel_product p s.unsigned.2).mpr m) ((panel_product p s.unsigned.2).mpr l))
    ((panel_product p s.unsigned.2).mpr n) ((panel_product p s.unsigned.2).mpr k)

theorem OrbitSource.height_evolve (s : OrbitSource K e f o) :
    Agree (Evolve (Links K) e f o (HeightAt K e o e e)) (HeightTable K) := by
  have p := s.site.2.2
  intro x y z
  constructor
  · rintro ⟨h,t,b,clock,v,base,run⟩
    obtain ⟨w,_,out,_⟩ := s.height_value x y
    have d := (s.height_shift e e _).mpr clock
    have ref := s.height_track ((s.height_shift _ _ _).mpr base) d ((s.height_at _ _ _).mp out) v
    exact ref.unique p s.unsigned.1 s.unsigned.2 ((s.height_unit h).mp d) run ▸ out
  intro hit
  obtain ⟨_,_,a,_⟩ := s.factor_value x y
  obtain ⟨_,_,d,_⟩ := s.factor_value e e
  obtain ⟨_,_,v,_⟩ := s.height_value e e
  exact ⟨_,_,_,(s.height_shift _ _ _).mp d,(s.height_at _ _ _).mp v,
    (s.height_shift _ _ _).mp a,s.height_track a d ((s.height_at _ _ _).mp hit)
      ((s.height_at _ _ _).mp v)⟩

theorem OrbitSource.height_feedback (s : OrbitSource K e f o) :
    HeightEquation K e f o ↔ Agree K (HeightTable K) := by
  let B := HeightAt K e o e e
  obtain ⟨_,g⟩ := s.2.2.2
  have sat := saturated_restore (L:=RawPath K e f o B) g.motion (fun _ _ _ _ => path_rows e f o B)
  have eq : Agree (SaturatedRead K e f (RawPath K e f o B)) (HeightTable K) :=
    fun x y z => (sat x y z).trans ((path_evolve s.site.2.2 s.site.1 B x y z).trans
      (s.height_evolve x y z))
  exact ⟨fun r x y z => (r x y z).trans (eq x y z),
    fun r x y z => (r x y z).trans (eq x y z).symm⟩

#print axioms OrbitSource.height_shift
#print axioms OrbitSource.height_unit
#print axioms OrbitSource.height_track
#print axioms OrbitSource.height_evolve
#print axioms OrbitSource.height_feedback
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
