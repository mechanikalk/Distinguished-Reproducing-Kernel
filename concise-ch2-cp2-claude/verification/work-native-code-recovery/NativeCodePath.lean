import NativeCodeQuick

/-! For two specified limits, synchronization reduces to a condition
on the codes of the two approximations. Extraction needs no uniform
choice of points. In the converse, Uniform realizes all the sample
fields and the eight quickness tests certify their rapidity. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
variable {X : Type} {Q : X → X → Prop} {e f i u v : X}
variable {z w : GaussianCode} {U V : Nat → X} {C D : Nat → GaussianCode}

def PathCodes (h : Three Q e f i) (u v : X) :=
  ∃ U V C D, PointRapidTo Q e f i U u ∧ PointRapidTo Q e f i V v ∧
    Realizes Q e f i C U ∧ Realizes Q e f i D V ∧
    QuickSamples Q e f (fun n => sample_codes h (C n) (D n))

private theorem raw_sample (h : Three Q e f i) (hu : PointEncoded Q e f i z u)
    (hv : PointEncoded Q e f i w v) {p l r m t j d y : X}
    (g : Sample Q e f u v p l r m t j d y) :
    SampleValues.Encoded Q e f i (sample_codes h z w) ⟨p,l,r,m,t,j,d,y⟩ := by
  obtain ⟨prod,cl,cr,first,second,sum,total,inv⟩ := g
  have hp := compute_mul h hu hv prod
  have hl := compute_star h hu cl
  have hr := compute_star h hp cr
  have hm := compute_mul h hl hu first
  have ht := compute_mul h hr hp second
  have hj := compute_add h hm ht sum
  have hd := compute_add h (CodeDraw.one h) hj total
  exact ⟨hp,hl,hr,hm,ht,hj,hd,compute_inv h hd inv⟩

/-- Fixed input streams. Any realizing codes for these inputs give
the same criterion, even when their denominators differ. -/
def RapidOutputs (Q : X → X → Prop) (e f i : X) (U V : Nat → X) :=
  ∃ W L R A B J Z Y : Nat → X,
    PointRapid Q e f i W ∧ PointRapid Q e f i L ∧ PointRapid Q e f i R ∧
    PointRapid Q e f i A ∧ PointRapid Q e f i B ∧ PointRapid Q e f i J ∧
    PointRapid Q e f i Z ∧ PointRapid Q e f i Y ∧
    ∀ n, Sample Q e f (U n) (V n) (W n) (L n) (R n) (A n) (B n) (J n) (Z n) (Y n)

theorem outputs_quick (h : Three Q e f i) (hc : Realizes Q e f i C U)
    (hd : Realizes Q e f i D V) (g : RapidOutputs Q e f i U V) :
    QuickSamples Q e f (fun n => sample_codes h (C n) (D n)) := by
  obtain ⟨W,L,R,A,B,J,Z,Y,rw',rl,rr,ra,rb,rj,rz,ry,steps⟩ := g
  let s : Nat → SampleValues X := fun n =>
    ⟨W n,L n,R n,A n,B n,J n,Z n,Y n⟩
  exact (quick_samples_rapid h (s:=s) (fun n => raw_sample h (hc n) (hd n) (steps n))).mpr
    ⟨rw',rl,rr,ra,rb,rj,rz,ry⟩

theorem outputs_iff_quick (h : Three Q e f i) (uni : Uniform Q e f i)
    (hu : PointRapid Q e f i U) (hv : PointRapid Q e f i V)
    (hc : Realizes Q e f i C U) (hd : Realizes Q e f i D V) :
    RapidOutputs Q e f i U V ↔ QuickSamples Q e f (fun n => sample_codes h (C n) (D n)) := by
  refine ⟨outputs_quick h hc hd,?_⟩
  intro quick
  obtain ⟨s,g⟩ := all_samples h uni hu hv
  have enc (n : Nat) := encoded_sample h (hc n) (hd n) (g n)
  obtain ⟨a,b,c,d,e',f',j,k⟩ := (quick_samples_rapid h (s:=s) enc).mp quick
  exact ⟨_,_,_,_,_,_,_,_,a,b,c,d,e',f',j,k,fun n => (g n).1⟩

theorem path_codes (h : Three Q e f i) (g : RapidPath Q e f i u v) : PathCodes h u v := by
  obtain ⟨U,V,W,L,R,A,B,J,Z,Y,hu,hv,rapid⟩ := g
  obtain ⟨C,hc,_⟩ := hu.1
  obtain ⟨D,hd,_⟩ := hv.1
  exact ⟨U,V,C,D,hu,hv,hc,hd,outputs_quick h hc hd ⟨W,L,R,A,B,J,Z,Y,rapid⟩⟩

theorem rapid_path_iff_codes (h : Three Q e f i) (uni : Uniform Q e f i) :
    RapidPath Q e f i u v ↔ PathCodes h u v := by
  refine ⟨path_codes h,?_⟩
  rintro ⟨U,V,C,D,hu,hv,hc,hd,quick⟩
  obtain ⟨W,L,R,A,B,J,Z,Y,rapid⟩ :=
    (outputs_iff_quick h uni hu.1 hv.1 hc hd).mpr quick
  exact ⟨U,V,W,L,R,A,B,J,Z,Y,hu,hv,rapid⟩

#print axioms PathCodes
#print axioms RapidOutputs
#print axioms outputs_quick
#print axioms outputs_iff_quick
#print axioms path_codes
#print axioms rapid_path_iff_codes
end Concise.NativeIncidenceDiagram.LocalBook.Profile
