import ParticleSymbols
import RHZonalSymbol

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f x q s v j S : X}

/-- Repeating the radial reading recovers exactly the same symbol row
    even if the two names of the quadrance or spread differ. -/
theorem particle_symbol_unique (w : rw_marked Q e o f M D₀ P) {q' s' : X}
    (read : hs_read Q e o true e x e o q s)
    (other : hs_read Q e o true e x e o q' s') (qs : am_mul Q e o q s S) :
    ∀ T, am_mul Q e o q' s' T ↔ SameRow Q T S := by
  obtain ⟨qr,st⟩ := hs_read_unique w read other
  intro T
  exact ⟨fun rt => am_congr w rt qs (am_rev qr) (am_rev st),
    fun ts => am_move w qs qr st (am_rev ts)⟩

/-- The inverse metric sends x to h²x. Contracting against x and
    applying the measured coordinate factor twice gives S = qs.
    Its density-weighted value is the same q²s that enters the
    normalized quadratic coefficient, also when q vanishes. -/
theorem particle_metric (w : rw_marked Q e o f M D₀ P)
    (read : hs_read Q e o true e x e o q s)
    (qq : am_mul Q e o q q v) (sv : am_mul Q e o s v j) :
    ∃ a h m b c y u S, ap_value Q e o x x a ∧ IntrinsicSum Q e a h ∧
      hs_cube Q e o s m ∧ PlaneDet Q e o f (ChartMetric Q e o true x x) m ∧
      am_mul Q e o s s b ∧ am_mul Q e o h b s ∧ am_mul Q e o h h c ∧
      ChartBack Q e o true x x x y ∧ ChartMetric Q e o true x x y x ∧
      am_mul Q e o c x y ∧ ap_value Q e o y x u ∧ am_mul Q e o a c u ∧
      (∃ p, am_mul Q e o b b p ∧ am_mul Q e o u p S) ∧
      am_mul Q e o q s S ∧ am_mul Q e o q S j := by
  obtain ⟨a,A,h,b,H,m,_,_,c,y,p,u,S,r,k,i,l,
    xx,aA,base,_,_,_,_,ss,bH,_,⟨_,hH,st⟩,sm,det,_,_,_,_,_,
    hh,back,metric,cy,HH,yx,ac,up,qr,rS,kk,ki,il,ql⟩ := zonal_symbol w read
  have ea := (ag_rows w am_refl aA am_refl).mpr base
  have hb := am_move w hH am_refl (am_rev bH) (am_rev st)
  have bb := am_move w HH (am_rev bH) (am_rev bH) am_refl
  have qs := (particle_symbol_unique w read read qr S).mpr (am_rev rS)
  have vk := am_congr w qq kk am_refl am_refl
  have ji := am_congr w sv (aq_comm w ki (ad_axis w sv)) am_refl vk
  have qj := am_move w ql am_refl am_refl (am_rev (am_trans ji il))
  exact ⟨a,h,m,b,c,y,u,S,xx,ea,sm,det,ss,hb,hh,back,metric,cy,yx,ac,⟨p,bb,up⟩,qs,qj⟩

#print axioms particle_symbol_unique
#print axioms particle_metric
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
