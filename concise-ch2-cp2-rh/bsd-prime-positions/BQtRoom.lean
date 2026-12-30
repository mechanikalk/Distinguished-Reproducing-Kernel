import BQtColumns
import BQtWindow
import BQtMove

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

/-- One strict descent works across the interval. Keep the entire
    divisor test in BSimRange. For each eligible prime all fresh
    insertions share both positions and their gap. -/
def BQtRoom (Q : X → X → Prop) (e o A B h : X) (C : X → Prop)
    (F H S : X → X → Prop) (x y : X) (U : X → Prop) : Prop :=
  ∃ b, rc_count Q e o b ∧ ∀ l t, rc_count Q e o l → rc_count Q e o t →
    ∃ s u v z, rc_count Q e o s ∧ BUSpan Q e o A B C x u ∧
      BUFree Q e o A B C u ∧ ¬ BUSpan Q e o A B C u x ∧
      BSimRange Q e o A B h (BVInsert Q F x y) H b l t s u v z ∧
      ∀ c p, rc_count Q e o c → ¬ SameRow Q c o → Within Q e o b c → Within Q e o c l →
        CountPrime Q e o p → BVAt Q e o p z c →
        U p ∧ ∃ a n d, BPtMark Q e o A B h (BVInsert Q F x y) H u v z c p a n d d ∧
          ∀ r g, S r g → BVFresh Q F r →
            BPtMark Q e o A B h (BVInsert Q F r g) H u v z c p a n d d

theorem bqt_room (w : rw_marked Q e o f M D P) {U' : X → Prop}
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) j H)
    (list : BVList Q e o A B i F) (ij : IntrinsicSum Q i e j)
    (closed : BUClosed Q e o A B C)
    (pt : BUPoint Q e o A B x y) (free : BUFree Q e o A B C x)
    (fresh : BVFresh Q F x) (marks : BCuList Q e o A B k S)
    (outside : BVOutside Q e o U') : BQtRoom Q e o A B h C F H S x y U' := by
  obtain ⟨b₁,hb₁,room⟩ := bsim_supply w hA hB mask nh path
    (bv_insert list ij pt fresh) closed ⟨y,pt⟩ free
  obtain ⟨b₂,hb₂,win⟩ := bqt_window w marks
  obtain ⟨b,hb,both⟩ := bb_middle_after w hb₁ hb₂
  obtain ⟨b₁b,b₂b,_⟩ := both b (bo_inside w)
  refine ⟨b,hb,?_⟩
  intro l t hl ht
  obtain ⟨k',hk,nk,all⟩ := bv_join w outside (bv_join w (win l hl)
    (bqt_columns w hA hB mask nh path list ij marks))
  obtain ⟨g,hg,high⟩ := bb_middle_after w hk ht
  obtain ⟨s,u,v,z,hs,xu,more,no,poles,d,m,vp,zp,vz,hd,nd,hm,cop,dv,every⟩ :=
    room b l g b₁b hl hg
  obtain ⟨kg,tg,_⟩ := high g (bo_inside w)
  refine ⟨s,u,v,z,hs,xu,more,no,⟨fun p hp le => poles p hp (within_trans w le tg),
    d,m,vp,zp,vz,hd,nd,hm,cop,dv,?_⟩,?_⟩
  · intro c hc nc bc cl
    obtain ⟨u',m',dc,um,some,cols⟩ := every c hc nc bc cl
    refine ⟨u',m',dc,um,some,?_⟩
    intro p hp
    refine ⟨(cols p hp).1,?_⟩
    intro hit
    obtain ⟨pg,rest⟩ := (cols p hp).2 hit
    exact ⟨fun le => pg (within_trans w le tg),rest⟩
  intro c p hc nc bc cl hp atC
  obtain ⟨_,_,_,_,_,cols⟩ := every c hc nc bc cl
  obtain ⟨pg,_,_,a,r,n,_,t',_,lr,cr,nt,_,cell,_,_,left,right⟩ :=
    (cols p hp).2 ((cols p hp).1.mpr atC)
  have lt := (bds_bound w (.inl right.2.2.2.1.1) hc).resolve_right
    (fun rc => read_no_back w lr (within_trans w rc cl))
  obtain ⟨d',gap⟩ := bpt_pair w cr lt left right
  have pk : ¬ CountDvd Q e o p k' := fun hit =>
    pg (within_trans w (divisor_within w hp.1 nk hit) kg)
  obtain ⟨good,avoid,col⟩ := all p hp pk
  refine ⟨good,a,n,d',⟨gap,t',nt,.inl ⟨cell,am_refl⟩⟩,?_⟩
  intro r' g' hit fr
  exact ⟨bqt_move w (bo_layer w (bu_reading w hA hB mask).1 path).2
    (bk_unit w (bu_start am_refl am_refl) path) gap (col r' g' hit fr)
    (avoid c hc nc (within_trans w b₂b bc) cl r' g' hit),t',nt,.inl ⟨cell,am_refl⟩⟩

#print axioms BQtRoom
#print axioms bqt_room
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
