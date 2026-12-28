import Bisection
namespace Paired.Band.Critical

/- Divide the translated score by the cubic in 3x-s. The quotient
is negative for both shifts. The two remainders have opposite signs.
Here h=d-3 and z=x-8d-15 are the nonnegative distances from the corner. -/

def weight43 (z h : Nat) : Nat :=
    382205952*h^7 + 286654464*h^6*z + 13943121786*h^6 + 89579520*h^5*z^2 + 8873944146*h^5*z +
    218819852352*h^5 + 14929920*h^4*z^3 + 2273939082*h^4*z^2 + 114528879666*h^4*z +
    1913919598224*h^4 + 1399680*h^3*z^4 + 295582770*h^3*z^3 + 23002142670*h^3*z^2 +
    787929384168*h^3*z + 10069455112668*h^3 + 69984*h^2*z^5 + 19880802*h^2*z^4 +
    2168567802*h^2*z^3 + 115562409804*h^2*z^2 + 3042081808974*h^2*z + 31840366568793*h^2 +
    1458*h*z^6 + 602154*h*z^5 + 91255734*h*z^4 + 6933817944*h*z^3 + 286826598072*h*z^2 +
    6227788076001*h*z + 55978347234080*h + 4374*z^6 + 1172232*z^5 + 132097716*z^4 +
    8027407719*z^3 + 278200321065*z^2 + 5233366541124*z + 41878218872292

def residue43 (z h : Nat) : Nat :=
    350161855956*h^9 + 85513663926*h^8*z + 11669016219840*h^8 + 5224432446*h^7*z^2 +
    2586212985456*h^7*z + 179130674686788*h^7 + 141904986534*h^6*z^2 + 35777431083726*h^6*z +
    1738400799325761*h^6 + 1748575343844*h^5*z^2 + 314261455488210*h^5*z +
    12246259374517401*h^5 + 13809240789957*h^4*z^2 + 2021409594498150*h^4*z +
    65274215375622987*h^4 + 80903229996681*h^3*z^2 + 9786727561701726*h^3*z +
    254729740141110807*h^3 + 353284696767546*h^2*z^2 + 31582311743859282*h^2*z +
    670338667949210568*h^2 + 794241670479732*h*z^2 + 57737156061585888*h*z +
    1041941143773406092*h + 707338559644992*z^2 + 45444086613394848*z + 715076219816611488

set_option maxHeartbeats 4000000 in
theorem divide43 (z h : Nat) :
    let x := (z:Int)+8*(h+3)+15
    6561*score x (h+2) + (weight43 z h:Int)*cubic (3*x-43) (3*(h+3)) =
      (residue43 z h:Int) := by
  simp only [weight43,residue43,score,rem,cubic,Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
  grind

theorem barrier43 (x : Int) (y : Nat) (hy : 2≤y) (hx : 8*((y:Int)+1)+15≤x)
    (hg : score x y<0) :
    0<cubic (3*x-43) (3*((y:Int)+1)) := by
  let z := (x-8*((y:Int)+1)-15).toNat
  let h := y-2
  have e := divide43 z h
  dsimp only at e
  rw [show (z:Int)+8*(h+3)+15=x by unfold z h; omega,
      show h+2=y by unfold h; omega,show 3*((h:Int)+3)=3*((y:Int)+1) by unfold h; omega] at e
  apply Int.lt_of_not_ge
  intro bad
  have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg (weight43 z h)) bad
  omega

#print axioms barrier43

def weight44 (z h : Nat) : Nat :=
    382205952*h^7 + 286654464*h^6*z + 14081473350*h^6 + 89579520*h^5*z^2 + 8925238206*h^5*z +
    223145268552*h^5 + 14929920*h^4*z^3 + 2283998310*h^4*z^2 + 115866104292*h^4*z +
    1970537535810*h^4 + 1399680*h^3*z^4 + 296674326*h^3*z^3 + 23208559506*h^3*z^2 +
    801895233366*h^3*z + 10466705183706*h^3 + 69984*h^2*z^5 + 19943010*h^2*z^4 +
    2184703488*h^2*z^3 + 117139237236*h^2*z^2 + 3114988484292*h^2*z + 33416581373535*h^2 +
    1458*h*z^6 + 603612*h*z^5 + 91811232*h*z^4 + 7010945550*h*z^3 + 292094251848*h*z^2 +
    6417151104249*h*z + 59335356152261*h + 4374*z^6 + 1176606*z^5 + 133199964*z^4 +
    8142507747*z^3 + 284541945768*z^2 + 5425668382869*z + 44837318435316

def residue44 (z h : Nat) : Nat :=
    555757771860*h^9 + 135722634966*h^8*z + 26139531916170*h^8 + 8291936142*h^7*z^2 +
    5970896508510*h^7*z + 521098497917748*h^7 + 339576767208*h^6*z^2 + 109102203421542*h^6*z +
    5809659198947001*h^6 + 5632966138230*h^5*z^2 + 1087080541159158*h^5*z +
    39902410960093377*h^5 + 49289081049369*h^4*z^2 + 6440205286614636*h^4*z +
    174006321253874532*h^4 + 243633838896603*h^3*z^2 + 22826211666828282*h^3*z +
    473734330640406846*h^3 + 648392379690834*h^2*z^2 + 46858873890679758*h^2*z +
    746656269740439552*h^2 + 946752329029428*h*z^2 + 49984199371709172*h*z +
    553320943868065404*h + 609308602203060*z^2 + 19064621835739476*z + 75319876676453904

set_option maxHeartbeats 4000000 in
theorem divide44 (z h : Nat) :
    let x := (z:Int)+8*(h+3)+15
    6561*score x (h+2) + (weight44 z h:Int)*cubic (3*x-44) (3*(h+3)) =
      -(residue44 z h:Int) := by
  simp only [weight44,residue44,score,rem,cubic,Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
  grind

theorem barrier44 (x : Int) (y : Nat) (hy : 2≤y) (hx : 8*((y:Int)+1)+15≤x)
    (hg : 0≤score x y) :
    cubic (3*x-44) (3*((y:Int)+1))≤0 := by
  let z := (x-8*((y:Int)+1)-15).toNat
  let h := y-2
  have e := divide44 z h
  dsimp only at e
  rw [show (z:Int)+8*(h+3)+15=x by unfold z h; omega,
      show h+2=y by unfold h; omega,show 3*((h:Int)+3)=3*((y:Int)+1) by unfold h; omega] at e
  apply Int.le_of_not_gt
  intro bad
  have := Int.mul_pos (show (0:Int)<weight44 z h by unfold weight44; omega) bad
  omega

#print axioms barrier44
end Paired.Band.Critical
