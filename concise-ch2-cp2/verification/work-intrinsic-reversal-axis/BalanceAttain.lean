import BalanceApprox

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionBalance
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {p q u v l m t w k : F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)

open PhaseGrowth

/-- Middle labels on the marked slice. The first coefficient is one,
    so shrinking the input toward the origin cannot simulate agreement. -/
def Replies (b : F) : Prop :=
  let K := Entries (compactPoint (F:=F))
  let Q := Links K
  Cone (b + -𝟙) ∧ ∃ x z y u, x ≠ po ∧ x.1=𝟙 ∧ Cycle.Exchange Q pe pf x z ∧
    Cycle.Plane Q pe pf po x y ∧ Cycle.Plane Q pe pf po y u ∧
    K x z pe ∧ K u z pe ∧ K y z (b,𝟘)

theorem unit_reply (F : Type) [Fld F] :
    Replies (𝟙 : F) ↔ CentreRoots (Entries (compactPoint (F:=F))) := by
  have r := (ReflectionExamples.model_frame F).1
  constructor
  · rintro ⟨_,x,z,y,u,nx,_,sw,t,_,left,_,mid⟩
    exact (RayCycle.cell_selection r).mp
      ⟨x,y,z,fun ox => nx (r.spine.pin ox),sw,t,left,mid⟩
  intro h
  obtain ⟨i,sq,sk⟩ := (RankTest.model_centre F).mp h
  obtain ⟨nx,sw,t,t',k,l,m⟩ := skew_cells sk
  have unit : cu (𝟙 + (𝟙 + -(i*i†))) = 𝟙 := by
    rw [sk,mul_neg,sq,neg_neg,addN,add0,cu,mul1,mul1]
  rw [unit] at m
  exact ⟨cone_diff _,_,_,_,_,nx,rfl,sw,t,t',k,l,m⟩

theorem near_reply (uniq : Range.Unique (Entries (compactPoint (F:=F))))
    (rep : Reproducing F) (ht : Cone t) (nt : t ≠ 𝟘) :
    ∃ b, Replies b ∧ Cone (t + -(b + -𝟙)) := by
  obtain ⟨_,_,_,_,all⟩ := approach_return uniq rep
  obtain ⟨n,later⟩ := all t ht nt
  obtain ⟨_,_,x,z,y,u,b,nx,hx,sw,r,s,l,f,m,low,high⟩ := later n (Nat.le_refl n)
  exact ⟨b,⟨low,x,z,y,u,nx,hx,sw,r,s,l,f,m⟩,high⟩

theorem strict_improvement (uniq : Range.Unique (Entries (compactPoint (F:=F))))
    (rep : Reproducing F) (h : Replies b) (ne : b ≠ 𝟙) :
    ∃ a, Replies a ∧ Cone (b + -a) ∧ b≠a := by
  let t := Fld.inv two*(b + -𝟙)
  have twice : t+t=b + -𝟙 := by
    calc
      _ = (two*Fld.inv two)*(b + -𝟙) := by unfold t; fring [two]
      _ = _ := by rw [mulI two_ne,one_mul]
  have ht : Cone t := cone_prod (cone_inv cone_two (mulI two_ne)) h.1
  have nt : t ≠ 𝟘 := by
    intro z
    rw [z,zero_add] at twice
    exact ne (neg_inj (neg_unique twice.symm).symm)
  obtain ⟨a,got,slack⟩ := near_reply uniq rep ht nt
  have eq : b + -a = t + (t + -(a + -𝟙)) := by
    rw [←addA,twice]
    fring
  refine ⟨a,got,eq.symm ▸ cone_join ht slack,?_⟩
  intro ba
  have zero : b + -a=𝟘 := by rw [ba,addN]
  exact nt (cone_complement ht slack (eq.symm.trans zero))

/-- In an order with incomparable elements a minimal attained label need not
    be least. Here any minimal reply forces the exact central phase. -/
theorem attained_iff (uniq : Range.Unique (Entries (compactPoint (F:=F))))
    (rep : Reproducing F) :
    (∃ b : F, Replies b ∧ ∀ a, Replies a → Cone (b + -a) → b=a) ↔
    CentreRoots (Entries (compactPoint (F:=F))) := by
  refine Iff.trans ?_ (unit_reply F)
  constructor
  · rintro ⟨b,h,least⟩
    rcases Fld.dec b 𝟙 with eq|ne
    · exact eq ▸ h
    obtain ⟨a,gap,smaller,diff⟩ := strict_improvement uniq rep h ne
    exact (diff (least a gap smaller)).elim
  intro h
  refine ⟨𝟙,h,?_⟩
  intro a ha diff
  have zero := cone_complement diff ha.1 (by fring)
  exact neg_inj (neg_unique zero).symm

#print axioms Replies
#print axioms unit_reply
#print axioms near_reply
#print axioms strict_improvement
#print axioms attained_iff
end Concise.FieldModel.SectionBalance
