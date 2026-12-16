import NativeFlowClosed

/-! The graph tests and the code tests preserve the same operations
at limits. Each transfer uses only the values needed at one index. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
variable {X : Type} {Q : X → X → Prop}
variable {e f i x : X} {C : Nat → GaussianCode} {U : X → X → Prop}
variable (h : Three Q e f i)
include h

theorem from_at (a : At Q e i U x) : ∃ C, Indexed Q e f i C U ∧ Arrive Q e f i C x := by
  obtain ⟨C,g⟩ := stream_of_trace h a.1
  exact ⟨C,g,(Indexed.fast_iff h g).mp a.2.1,(Indexed.end_iff h g x).mp a.2.2⟩

theorem from_arrive (a : Arrive Q e f i C x) : ∃ U, Indexed Q e f i C U ∧ At Q e i U x := by
  obtain ⟨U,p,g⟩ := trace_of_stream h C
  exact ⟨U,g,p,(Indexed.fast_iff h g).mpr a.1,(Indexed.end_iff h g x).mpr a.2⟩

theorem through_iff {T S : X → X → X → Prop} (eq : ∀ x y z, T x y z ↔ S x y z) :
    GraphThrough Q e i T ↔ Through Q e f i S := by
  constructor
  · intro act C D E x y z xc yd ze each
    obtain ⟨_,u,ax⟩ := from_arrive h xc
    obtain ⟨_,v,ay⟩ := from_arrive h yd
    obtain ⟨_,w,az⟩ := from_arrive h ze
    apply (eq x y z).mp
    apply act ax ay az
    intro j mj
    obtain ⟨n,hj⟩ := (mark_iff_numeral h j).mp mj
    obtain ⟨a,b,c,da,db,dc,s⟩ := each n
    exact ⟨a,b,c,(u hj a).mpr da,(v hj b).mpr db,(w hj c).mpr dc,(eq _ _ _).mpr s⟩
  · intro act U V W x y z ax ay az each
    obtain ⟨_,u,xc⟩ := from_at h ax
    obtain ⟨_,v,yd⟩ := from_at h ay
    obtain ⟨_,w,ze⟩ := from_at h az
    apply (eq x y z).mpr
    apply act xc yd ze
    intro n
    obtain ⟨j,hj⟩ := CodeDraw.number h n
    obtain ⟨a,b,c,da,db,dc,t⟩ := each j (Seed.numeral_mark h hj)
    exact ⟨a,b,c,(u hj a).mp da,(v hj b).mp db,(w hj c).mp dc,(eq _ _ _).mp t⟩

theorem graph_iff : GraphClosed Q e i ↔ Continuity Q e f i := by
  have sum := through_iff h (projective_plus h)
  have mul := through_iff h (projective_times h)
  constructor
  · intro g
    refine ⟨?_,sum.mp g.plus,mul.mp g.times,?_⟩
    · intro C rapid
      obtain ⟨_,p,u⟩ := trace_of_stream h C
      obtain ⟨x,lim⟩ := g.finish p ((Indexed.fast_iff h u).mpr rapid)
      exact ⟨x,(Indexed.end_iff h u x).mp lim⟩
    · intro C D x y xc yd each
      obtain ⟨_,u,ax⟩ := from_arrive h xc
      obtain ⟨_,v,ay⟩ := from_arrive h yd
      apply (Projective.star_iff h x y).mp
      apply g.star ax ay
      intro j mj
      obtain ⟨n,hj⟩ := (mark_iff_numeral h j).mp mj
      obtain ⟨a,b,da,db,s⟩ := each n
      exact ⟨a,b,(u hj a).mpr da,(v hj b).mpr db,(Projective.star_iff h _ _).mpr s⟩
  · intro c
    refine ⟨?_,sum.mpr c.plus,mul.mpr c.times,?_⟩
    · intro U printed fast
      obtain ⟨_,u⟩ := stream_of_trace h printed
      obtain ⟨x,lim⟩ := c.finish ((Indexed.fast_iff h u).mp fast)
      exact ⟨x,(Indexed.end_iff h u x).mpr lim⟩
    · intro U V x y ax ay each
      obtain ⟨_,u,xc⟩ := from_at h ax
      obtain ⟨_,v,yd⟩ := from_at h ay
      apply (Projective.star_iff h x y).mpr
      apply c.star xc yd
      intro n
      obtain ⟨j,hj⟩ := CodeDraw.number h n
      obtain ⟨a,b,da,db,s⟩ := each j (Seed.numeral_mark h hj)
      exact ⟨a,b,(u hj a).mp da,(v hj b).mp db,(Projective.star_iff h _ _).mp s⟩

#print axioms from_at
#print axioms from_arrive
#print axioms through_iff
#print axioms graph_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
