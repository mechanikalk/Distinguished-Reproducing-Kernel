import ModReturnPair

/-! Passing between code limits and graph limits only needs the finite
basis. No stream of witnesses and no prior closure of point limits. -/
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit
open Concise.NativeIncidenceDiagram (GaussianCode)
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Flow
variable {X : Type} {Q : X → X → Prop}
variable {e f i x : X} {C : Nat → GaussianCode} {U : X → X → Prop}
variable (h : Basis.Basic Q e f i)
include h

theorem code_fast (ind : Flow.Indexed Q e f i C U) : Flow.FastGraph Q e U ↔ Flow.RapidCode Q e f C := by
  apply (Basis.fast_iff h ind).trans
  exact ⟨fun a n r s nr ns => a n r s ((Basis.order_iff h n r).mpr nr) ((Basis.order_iff h n s).mpr ns),
    fun a n r s nr ns => a n r s ((Basis.order_iff h n r).mp nr) ((Basis.order_iff h n s).mp ns)⟩

theorem code_end (ind : Flow.Indexed Q e f i C U) (x : X) : Flow.End Q e U x ↔ Flow.Tends Q e f i C x := by
  constructor
  · intro lim c pos
    obtain ⟨t,view⟩ := Basis.draw h c
    have enc := Basis.complete h view
    obtain ⟨j,mj,tail⟩ := lim t ((Basis.positive_code h t).mpr ⟨c,pos,enc⟩)
    obtain ⟨N,hj⟩ := (Basis.mark_iff_numeral h j).mp mj
    refine ⟨N,?_⟩
    intro n late u draw
    obtain ⟨r,hr⟩ := h.number n
    exact (Basis.ball_iff h enc u x).mp
      (tail r ((Basis.mark_iff_numeral h _).mpr ⟨n,hr⟩)
        ((Basis.later_iff h hj hr).mpr late) u ((ind hr u).mpr draw))
  · intro lim t pos
    obtain ⟨c,pc,enc⟩ := (Basis.positive_code h t).mp pos
    obtain ⟨N,tail⟩ := lim c pc
    obtain ⟨j,hj⟩ := h.number N
    refine ⟨j,(Basis.mark_iff_numeral h _).mpr ⟨N,hj⟩,?_⟩
    intro r mr late u draw
    obtain ⟨n,hr⟩ := (Basis.mark_iff_numeral h r).mp mr
    exact (Basis.ball_iff h enc u x).mpr
      (tail n ((Basis.later_iff h hj hr).mp late) u ((ind hr u).mp draw))

theorem indexed_arrive (ind : Flow.Indexed Q e f i C U) (a : Flow.At Q e i U x) : Flow.Arrive Q e f i C x :=
  ⟨(code_fast h ind).mp a.2.1,(code_end h ind x).mp a.2.2⟩

theorem code_from_at (a : Flow.At Q e i U x) : ∃ C, Flow.Indexed Q e f i C U ∧ Flow.Arrive Q e f i C x := by
  obtain ⟨C,g⟩ := Basis.stream_of_trace h a.1
  exact ⟨C,g,indexed_arrive h g a⟩

theorem code_from_arrive (a : Flow.Arrive Q e f i C x) : ∃ U, Flow.Indexed Q e f i C U ∧ Flow.At Q e i U x := by
  obtain ⟨U,p,g⟩ := Basis.trace_of_stream h C
  exact ⟨U,g,p,(code_fast h g).mpr a.1,(code_end h g x).mpr a.2⟩

theorem code_through_iff {T S : X → X → X → Prop} (eq : ∀ x y z, T x y z ↔ S x y z) :
    Flow.GraphThrough Q e i T ↔ Flow.Through Q e f i S := by
  constructor
  · intro act C D E x y z xc yd ze each
    obtain ⟨_,u,ax⟩ := code_from_arrive h xc
    obtain ⟨_,v,ay⟩ := code_from_arrive h yd
    obtain ⟨_,w,az⟩ := code_from_arrive h ze
    apply (eq x y z).mp
    apply act ax ay az
    intro j mj
    obtain ⟨n,hj⟩ := (Basis.mark_iff_numeral h j).mp mj
    obtain ⟨a,b,c,da,db,dc,s⟩ := each n
    exact ⟨a,b,c,(u hj a).mpr da,(v hj b).mpr db,(w hj c).mpr dc,(eq _ _ _).mpr s⟩
  · intro act U V W x y z ax ay az each
    obtain ⟨_,u,xc⟩ := code_from_at h ax
    obtain ⟨_,v,yd⟩ := code_from_at h ay
    obtain ⟨_,w,ze⟩ := code_from_at h az
    apply (eq x y z).mpr
    apply act xc yd ze
    intro n
    obtain ⟨j,hj⟩ := h.number n
    obtain ⟨a,b,c,da,db,dc,t⟩ := each j ((Basis.mark_iff_numeral h _).mpr ⟨n,hj⟩)
    exact ⟨a,b,c,(u hj a).mp da,(v hj b).mp db,(w hj c).mp dc,(eq _ _ _).mp t⟩

theorem code_graph_iff : Flow.GraphClosed Q e i ↔ Flow.Continuity Q e f i := by
  have sum := code_through_iff h (h.panel.plus_iff)
  have mul := code_through_iff h (h.panel.times_iff)
  constructor
  · intro g
    refine ⟨?_,sum.mp g.plus,mul.mp g.times,?_⟩
    · intro C rapid
      obtain ⟨_,p,u⟩ := Basis.trace_of_stream h C
      obtain ⟨x,lim⟩ := g.finish p ((code_fast h u).mpr rapid)
      exact ⟨x,(code_end h u x).mp lim⟩
    · intro C D x y xc yd each
      obtain ⟨_,u,ax⟩ := code_from_arrive h xc
      obtain ⟨_,v,ay⟩ := code_from_arrive h yd
      apply (h.panel.star_iff x y).mp
      apply g.star ax ay
      intro j mj
      obtain ⟨n,hj⟩ := (Basis.mark_iff_numeral h j).mp mj
      obtain ⟨a,b,da,db,s⟩ := each n
      exact ⟨a,b,(u hj a).mpr da,(v hj b).mpr db,(h.panel.star_iff _ _).mpr s⟩
  · intro c
    refine ⟨?_,sum.mpr c.plus,mul.mpr c.times,?_⟩
    · intro U printed fast
      obtain ⟨_,u⟩ := Basis.stream_of_trace h printed
      obtain ⟨x,lim⟩ := c.finish ((code_fast h u).mp fast)
      exact ⟨x,(code_end h u x).mpr lim⟩
    · intro U V x y ax ay each
      obtain ⟨_,u,xc⟩ := code_from_at h ax
      obtain ⟨_,v,yd⟩ := code_from_at h ay
      apply (h.panel.star_iff x y).mpr
      apply c.star xc yd
      intro n
      obtain ⟨j,hj⟩ := h.number n
      obtain ⟨a,b,da,db,s⟩ := each j ((Basis.mark_iff_numeral h _).mpr ⟨n,hj⟩)
      exact ⟨a,b,(u hj a).mp da,(v hj b).mp db,(h.panel.star_iff _ _).mp s⟩

#print axioms code_fast
#print axioms code_end
#print axioms indexed_arrive
#print axioms code_from_at
#print axioms code_from_arrive
#print axioms code_through_iff
#print axioms code_graph_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit
