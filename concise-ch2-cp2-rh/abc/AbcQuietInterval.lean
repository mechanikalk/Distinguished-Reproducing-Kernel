import AbcQuietBlock
import AbcQuietLower
import AbcQuietScale

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {N Y U V I : X}

/-- The interval starts at p and excludes q. The complete set of
    surviving columns is unchanged at each index through k. -/
def AbcQuietInterval (Q : X → X → Prop) (e o k N Y I : X) : Prop :=
  ∃ p q, rc_count Q e o p ∧ Within Q e o N p ∧ IntrinsicSum Q p I q ∧ Within Q e o q Y ∧
    (∃ v, ∀ j, rc_count Q e o j → Within Q e o j k →
      AbcCommonColumn Q e o (fun c => AbcEarlyHeight Q e o j c ∧ Smaller Q e o c q) v) ∧
    ∀ j, rc_count Q e o j → Within Q e o j k →
      (∀ v, AbcCommonColumn Q e o (fun c => AbcEarlyHeight Q e o j c ∧ Smaller Q e o c p) v ↔
        AbcCommonColumn Q e o (fun c => AbcEarlyHeight Q e o j c ∧ Smaller Q e o c q) v) ∧
      ∀ c, rc_count Q e o c → Within Q e o p c → Smaller Q e o c q →
        (¬ AbcEarlyHeight Q e o j c) ∧
        ∀ a b n r, AbcPoint Q e o a b c n r → AbcEstimate Q e o c r j e

theorem abc_quiet_interval (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (hN : rc_count Q e o N) (NN : IntrinsicSum Q N N Y)
    (data : AbcQuietScale Q e o k a b h N Y U V I) :
    AbcQuietInterval Q e o k N Y I := by
  obtain ⟨hU,_,hV,hI,_,UV,_,⟨t,_,_,IV,tN,_⟩,codes⟩ := data
  obtain ⟨p,q,hp,Np,pI,qY,free⟩ := abc_quiet_block w hk hN NN hI hV IV tN hU UV codes
  have hq := count_add w hp hI pI
  obtain ⟨v,col⟩ := abc_common_column_prefix w (AbcEarlyHeight Q e o k) hq
  refine ⟨p,q,hp,Np,pI,qY,⟨v,?_⟩,?_⟩
  · intro j _ jk
    refine ⟨col.1,?_⟩
    rintro c hc nc ⟨pick,d,hd,_,cd⟩
    exact col.2 c hc nc ⟨abc_quiet_lower w hk jk pick,d,hd,cd⟩
  intro j _ jk
  have clear : ∀ c, rc_count Q e o c → Within Q e o p c → Smaller Q e o c q →
      ¬ AbcEarlyHeight Q e o j c :=
    fun c hc pc cq hit => free c hc pc cq (abc_quiet_lower w hk jk hit)
  refine ⟨?_,fun c hc pc cq => ⟨clear c hc pc cq,fun _ _ _ _ =>
    abc_quiet_clean w (clear c hc pc cq)⟩⟩
  intro z
  constructor
  · intro start
    refine ⟨start.1,?_⟩
    rintro c hc nc ⟨hit,cq⟩
    have cp := (abc_order w hp hc).resolve_left (fun pc => clear c hc pc cq hit)
    exact start.2 c hc nc ⟨hit,cp⟩
  intro stop
  refine ⟨stop.1,?_⟩
  rintro c hc nc ⟨hit,cp⟩
  have cq := (abc_order w hq hc).resolve_left (fun qc =>
    read_no_back w cp (within_trans w (show Within Q e o p q from ⟨I,hI,pI⟩) qc))
  exact stop.2 c hc nc ⟨hit,cq⟩

/-- Count just the distinct heights. Different decompositions or
    indices selecting the same height never require separate rows. -/
theorem abc_quiet_count (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (data : AbcQuietScale Q e o k a b h N Y U V I) :
    AbcAtMost Q e o U (fun c d f' => SameRow Q c d ∧ SameRow Q c f' ∧ Within Q e o c Y ∧
      ∃ j, rc_count Q e o j ∧ Within Q e o j k ∧ AbcEarlyHeight Q e o j c) := by
  obtain ⟨hU,_,_,_,_,_,_,_,A,cover,read⟩ := data
  intro n T hn all sep
  refine abc_pigeon w (R := fun x i => ∃ c d z, T x c d z ∧ SameRow Q c d ∧
    SameRow Q c z ∧ A c i) hn hU ?_ ?_
  · intro x hx xn
    obtain ⟨c,d,z,tx,cd,cz,cY,j,_,jk,pick⟩ := all x hx xn
    obtain ⟨i,hi,iU,ci⟩ := cover c ⟨abc_quiet_lower w hk jk pick,cY⟩
    exact ⟨i,hi,iU,c,d,z,tx,cd,cz,ci⟩
  rintro x y i j ⟨c,d,z,tx,cd,cz,ci⟩ ⟨r,s,t,ty,rs,rt,rj⟩ ij
  have cr := read c r i j ci rj ij
  exact sep x y c d z r s t tx ty cr (am_trans (am_rev cd) (am_trans cr rs))
    (am_trans (am_rev cz) (am_trans cr rt))

#print axioms AbcQuietInterval
#print axioms abc_quiet_interval
#print axioms abc_quiet_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
