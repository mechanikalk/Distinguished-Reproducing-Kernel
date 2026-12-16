import SignedRayMiddle
import SignedOrbitTables
import SignedNameAcross
import SignedRebase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

variable {K' L' : X → X → X → Prop}

/-- Keep both input points fixed. Changing the unit to its opposite
    reverses the output on each table, including every name at zero. -/
theorem hs_ray_outputs (w : rw_marked Q i o f M D P)
    (s : rax_solution Q i K L) (t : rax_solution Q j K' L')
    (ij : IntrinsicSum Q i j o) (zz : IntrinsicSum Q z a o) (x y : X) :
    (K x y z ↔ K' x y a) ∧ (L x y z ↔ L' x y a) := by
  have g := (an_map w).1
  obtain ⟨u,ux⟩ := g.1.2.1 x
  obtain ⟨v,vy⟩ := g.1.2.1 y
  obtain ⟨first,second⟩ := hs_name_carry s t (hs_ray_neg w) ij
  obtain ⟨left,right⟩ := hs_orbit_entries s g ux vy z
  exact ⟨left.symm.trans (first ux vy zz),right.symm.trans (second ux vy zz)⟩

/-- Either table recognizes the chosen sign by its constant rows.
    None of the constant outputs of the other orientation can agree. -/
theorem hs_ray_distinguish (w : rw_marked Q i o f M D P)
    (s : rax_solution Q i K L) (t : rax_solution Q j K' L')
    (ij : IntrinsicSum Q i j o) (x : X) :
    ¬ ((hs_unit K x ∨ hs_unit L x) ∧ (hs_unit K' x ∨ hs_unit L' x)) := by
  rintro ⟨one,two⟩
  have ix := one.elim (hs_common_unit s).1.mp (hs_common_unit s).2.mp
  have jx := two.elim (hs_common_unit t).1.mp (hs_common_unit t).2.mp
  exact an_distinct w ij (fun z => (ix z).trans (jx z).symm)

/-- Recover a pair for each sign. Both have unit length in the
    first chart. The relation on the output names is completely
    determined by the additive opposite in that same chart. -/
theorem hs_ray_both (frame : hs_ray_frame Q e o f R N)
    (some : ¬ ∀ x y, Aligned Q x y → ¬ Q x y) :
    ∃ i j z K L K' L', rax_solution Q i K L ∧ rax_solution Q j K' L' ∧
      IntrinsicSum Q i j z ∧ ¬ SameRow Q i j ∧
      ap_value Q i z i i i ∧ ap_value Q i z j j i ∧
      (∀ x, ¬ ((hs_unit K x ∨ hs_unit L x) ∧ (hs_unit K' x ∨ hs_unit L' x))) ∧
      ∀ a b, IntrinsicSum Q a b z → ∀ x y,
        (K x y a ↔ K' x y b) ∧ (L x y a ↔ L' x y b) := by
  obtain ⟨i,j,_,z,_,_,_,_,w,ij,sep,_,_,_,units⟩ := hs_ray_middles frame some
  obtain ⟨ii,K,L,s⟩ := units i (.inl am_refl)
  obtain ⟨jj,K',L',t⟩ := units j (.inr am_refl)
  exact ⟨i,j,z,K,L,K',L',s,t,ij,sep,ii,jj,hs_ray_distinguish w s t ij,
    fun _ _ ab => hs_ray_outputs w s t ij ab⟩

/-- Read back an uncalibrated frame and exclude the branch with no
    contact on any line. This direction starts with a solution. -/
theorem hs_ray_back (s : rax_solution Q i K L) :
    (¬ ∀ x y, Aligned Q x y → ¬ Q x y) ∧ ∃ o f R N, hs_ray_frame Q i o f R N := by
  obtain ⟨⟨o,f,R,N,sym,zero,level,rot,fi,slide,oi,cover,turn⟩,test⟩ :=
    hs_orbit_input.mpr ⟨K,L,s⟩
  have frame : hs_ray_frame Q i o f R N := ⟨sym,zero,rot,fi,slide,oi,cover,turn,test⟩
  refine ⟨(hs_ray_contact frame).mpr ?_,o,f,R,N,frame⟩
  rcases level with ii|⟨n,no,ni⟩
  · exact ⟨i,rw_align (.inl rfl),ii⟩
  have axial := (cover n).resolve_left (fun ⟨t,ft,nt⟩ => zero t ((slide.along no t ft).mp nt))
  exact ⟨n,axial,ni⟩

/-- An arbitrary frame witnesses existence of some solution precisely
    when its two directions are distinct. The original point e need
    not support a solution with e itself as unit. -/
theorem hs_ray_iff (frame : hs_ray_frame Q e o f R N) :
    (∃ i K L, rax_solution Q i K L) ↔ ¬ Aligned Q e f := by
  constructor
  · rintro ⟨i,K,L,s⟩
    exact (hs_ray_transverse frame).mp (hs_ray_back s).1
  intro off
  obtain ⟨i,_,_,_,_,_,_,_,marked⟩ := hs_ray_normal frame ((hs_ray_transverse frame).mpr off)
  exact ⟨i,un_support.mp marked⟩

#print axioms hs_ray_outputs
#print axioms hs_ray_distinguish
#print axioms hs_ray_both
#print axioms hs_ray_back
#print axioms hs_ray_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
