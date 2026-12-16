import ReturnGridCoordinates
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Concise.FiniteGrid
open ClaudeModel ClaudeModel.Fld
variable {F : Type} [Fld F]


theorem triple {a b u v w t : F} (hu : u ≠ 𝟘) (ha : a ≠ 𝟘)
    (e1 : a*v=b*u) (e2 : a*w=b*v) (e3 : a*t=b*w) (e : t=u+u) :
    ∃ r : F, r*r*r=𝟙+𝟙 := by
  obtain ⟨j,hj⟩ : ∃ j, a * j = 𝟙 := ⟨_,mulI ha⟩
  let r := j*b
  have next {x y : F} (h : a*x=b*y) : x = r*y :=
    Eq.trans (inv_cancel hj x).symm
      ((congrArg (fun z => j*z) h).trans (mulA j b y).symm)
  have k : r*r*r*u = (𝟙+𝟙)*u := by
    rw [mulA (r*r),mulA r r,← next e1,← next e2,← next e3,e]
    fring
  exact ⟨r,mul_cancel hu ((mulC _ _).trans (k.trans (mulC _ _)))⟩

/-- A projective interpretation of a finite grid forces the cubic
equation, with no assumption about which labels play origin or unit. -/
theorem sound (h : test (ClaudeModel.Q (F:=F))) :
    ∃ r : F, r*r*r=𝟙+𝟙 := by
  obtain ⟨X,Y,O,U,E,B,T,R,A,S,C,W,x,y,z,d,g,m,hx,hy,ho,
    ⟨nu,ne,nb,nr,na,ns,nc,nw⟩,⟨uy,ex,tx,tz⟩,
    ⟨dy,od,ud,ad,cd,td⟩,⟨gy,tg,eg,bg⟩,⟨my,om,rm,sm',wm⟩,
    p1,p2,p3,p4,p5,p6,p7⟩ := h
  have vert := @equal_coord F _ Y X y x z
  have vy := fun {P R S : Pt F} => vert (P:=P) (R:=R) (S:=S)
    ⟨hy.2.1,hy.1,hy.2.2⟩ ⟨hx.2.1,hx.1,hx.2.2⟩
  obtain ⟨ub,ur⟩ := vy p1 nu nb nr
  have ue := (equal_coord hx hy p2 nu ne ne).1
  have ra := (equal_coord hx hy p3 nr na na).1
  have as' := (vy p4 na ns ns).1
  have sc := (equal_coord hx hy p5 ns nc nc).1
  have cw := (vy p6 nc nw nw).1
  have wb := (equal_coord hx hy p7 nw nb nb).1
  obtain ⟨a,di⟩ := through_origin hx hy ho dy od
  obtain ⟨b,prod⟩ := through_origin hx hy ho my om
  obtain ⟨c,k,f⟩ := slope hx hy gy
  have vt := f T tg
  rw [(incident _ _).mp tz,mul_zero,add0,(di T td).1,mulC a,mulC c] at vt
  have ac := mul_cancel (nonzero _ _ tx) vt
  subst c
  have et := finite (f E eg) ne
  rw [axis_point _ _ _ ex,mul_zero,zero_add] at et
  have dup := finite (f B bg) nb
  rw [← ub,← (di U ud).2 nu,← et,← ue] at dup
  have hu := live uy nu
  have ha : a ≠ 𝟘 := by
    intro t
    exact hu (((di U ud).2 nu).trans (by rw [t,zero_mul]))
  apply triple (b:=b) (v:=coord y z R) (w:=coord y z S) (t:=coord y z W) hu ha
  · rw [(prod R rm).2 nr,← ur,(di U ud).2 nu]
    fring
  · rw [(prod S sm').2 ns,← as',ra,(di A ad).2 na]
    fring
  · rw [(prod W wm).2 nw,← cw,sc,(di C cd).2 nc]
    fring
  · exact wb.trans dup

#print axioms triple
#print axioms sound
end Concise.FiniteGrid
