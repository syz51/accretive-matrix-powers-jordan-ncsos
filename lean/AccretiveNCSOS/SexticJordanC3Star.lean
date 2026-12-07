import AccretiveNCSOS.Q4SchurEngine

/-!
# Exact All-`n` Sextic Jordan-Split `c₃* = (73 - 13√13)/54` Closure & Full `13 × 13` Complex Dual Wall

Certifies the exact Jordan-split sextic NC-SOS constant and full 13-word complex unsplit dual ceiling:
1. `sextic_jordan_exact_c3star_inequality`: Exact all-`n` closure of the `0.968%` gap
   `23/48 → c₃* = (73 - 13√13)/54` via `5` rank-revealing `ℚ(t)` (`3 t⁴ + t² - 1 = 0`)
   Jordan-split Gram blocks (`17` squares total, expanding to `21` Frobenius norms).
2. `sextic_unsplit_23_48_dual_ceiling`: Full `13 × 13` real-symmetric PSD dual pseudo-moment
   functional on all 13 weight-6 words in `(R, B)` (with single nonzero non-`(A, B)` moment
   `t_{R³ B² R B²} = 25/144`), verified PSD over all `v : Fin 13 → ℂ` via an exact 6-square
   Hermitian factorization.
3. `sextic_unsplit_23_48_sos_impossibility`: Formal weak-duality impossibility `c ≤ 23/48` over
   arbitrary finite lists `ps : List (Fin 13 → ℂ)` of complex weight-6 polynomials in `ℂ⟨R, B⟩`.
-/

open scoped Matrix BigOperators ComplexOrder

universe u

namespace AccretiveNCSOS
namespace SexticC3CertData

def tLo : ℤ := 6589829632931832
def tHi : ℤ := 6589829632931833
def tD : ℤ := 10000000000000000
def x3_3 : List (ℤ × List Sym3) := [(1, [.A, .A, .A]), (-1, [.A, .M, .M]), (-1, [.A, .P, .P]), (-1, [.M, .A, .M]), (1, [.M, .A, .P]), (-1, [.M, .M, .A]), (1, [.P, .A, .M]), (-1, [.P, .A, .P]), (-1, [.P, .P, .A])]
def y3_3 : List (ℤ × List Sym3) := [(-1, [.A, .A, .M]), (1, [.A, .A, .P]), (-1, [.A, .M, .A]), (1, [.A, .P, .A]), (-1, [.M, .A, .A]), (1, [.M, .M, .M]), (1, [.P, .A, .A]), (-1, [.P, .P, .P])]

def blk0_B : List (List (ℤ × List Sym3)) := [[(1, [.M, .A, .M]), (1, [.P, .A, .P])], [(1, [.A, .M, .M]), (1, [.A, .P, .P]), (1, [.M, .M, .A]), (1, [.P, .P, .A])], [(1, [.M, .A, .P]), (1, [.P, .A, .M])], [(1, [.A, .M, .A]), (1, [.A, .P, .A])], [(1, [.A, .A, .A])], [(1, [.A, .A, .M]), (1, [.A, .A, .P]), (1, [.M, .A, .A]), (1, [.P, .A, .A])], [(1, [.M, .M, .M]), (1, [.P, .P, .P])]]
def blk0_X : List (List Q4Int) := [
  [⟨6192, 864, -2304, -5184⟩, ⟨-6327, 7200, -5472, 8532⟩, ⟨5364, 864, -6912, -5184⟩, ⟨4410, -8604, 4680, -8640⟩, ⟨13248, -18054, 9234, -13680⟩, ⟨4842, -3294, -1152, -6624⟩, ⟨0, -2718, 0, -1242⟩],
  [⟨-6327, 7200, -5472, 8532⟩, ⟨2700, -432, 1152, 2592⟩, ⟨-5913, 3168, -3168, 8532⟩, ⟨1080, 0, 0, 0⟩, ⟨-4128, 3888, -1947, 1116⟩, ⟨-4770, 3294, 576, 6624⟩, ⟨-2016, 1359, 0, 621⟩],
  [⟨5364, 864, -6912, -5184⟩, ⟨-5913, 3168, -3168, 8532⟩, ⟨4536, 864, -2304, -5184⟩, ⟨-6966, 8604, -4680, 8640⟩, ⟨4416, -4950, -510, 2448⟩, ⟨3978, -2610, -504, -6624⟩, ⟨0, 1890, 0, -1242⟩],
  [⟨4410, -8604, 4680, -8640⟩, ⟨1080, 0, 0, 0⟩, ⟨-6966, 8604, -4680, 8640⟩, ⟨-7200, 2736, 13032, 3168⟩, ⟨-1368, 13152, -7308, -17958⟩, ⟨-4416, 5373, -399, 2808⟩, ⟨8604, -10368, 8640, -17064⟩],
  [⟨13248, -18054, 9234, -13680⟩, ⟨-4128, 3888, -1947, 1116⟩, ⟨4416, -4950, -510, 2448⟩, ⟨-1368, 13152, -7308, -17958⟩, ⟨-320, 0, 4160, 0⟩, ⟨-96, -6576, 3021, 11661⟩, ⟨6552, -9288, 8064, -13248⟩],
  [⟨4842, -3294, -1152, -6624⟩, ⟨-4770, 3294, 576, 6624⟩, ⟨3978, -2610, -504, -6624⟩, ⟨-4416, 5373, -399, 2808⟩, ⟨-96, -6576, 3021, 11661⟩, ⟨4392, -1368, -6516, -1584⟩, ⟨342, -108, 0, -1296⟩],
  [⟨0, -2718, 0, -1242⟩, ⟨-2016, 1359, 0, 621⟩, ⟨0, 1890, 0, -1242⟩, ⟨8604, -10368, 8640, -17064⟩, ⟨6552, -9288, 8064, -13248⟩, ⟨342, -108, 0, -1296⟩, ⟨2304, 0, 0, 0⟩]
]
def blk0_gs : List ℤ := [27, 432, 1296, 3, 1]
def blk1_B : List (List (ℤ × List Sym3)) := [[(1, [.A, .M, .M]), (1, [.A, .P, .P]), (-1, [.M, .M, .A]), (-1, [.P, .P, .A])], [(1, [.A, .A, .M]), (1, [.A, .A, .P]), (-1, [.M, .A, .A]), (-1, [.P, .A, .A])]]
def blk1_X : List (List Q4Int) := [
  [⟨19, 0, 0, 0⟩, ⟨-13, 0, 0, 0⟩],
  [⟨-13, 0, 0, 0⟩, ⟨11, 0, 0, 0⟩]
]
def blk1_gs : List ℤ := [360, 1]
def blk2_B : List (List (ℤ × List Sym3)) := [[(1, [.A, .M, .A]), (-1, [.A, .P, .A])], [(1, [.A, .M, .M]), (-1, [.A, .P, .P]), (1, [.M, .M, .A]), (-1, [.P, .P, .A])], [(1, [.M, .M, .M]), (-1, [.P, .P, .P])], [(1, [.M, .A, .M]), (-1, [.P, .A, .P])], [(1, [.A, .A, .M]), (-1, [.A, .A, .P]), (1, [.M, .A, .A]), (-1, [.P, .A, .A])]]
def blk2_X : List (List Q4Int) := [
  [⟨1376, 0, 178, 216⟩, ⟨-36, 0, 0, 0⟩, ⟨531, -672, 384, 0⟩, ⟨-408, 0, 0, 0⟩, ⟨-128, 240, -403, 672⟩],
  [⟨-36, 0, 0, 0⟩, ⟨60, 0, 0, 0⟩, ⟨-12, 0, 0, 0⟩, ⟨12, 0, 0, 0⟩, ⟨0, -66, 12, 0⟩],
  [⟨531, -672, 384, 0⟩, ⟨-12, 0, 0, 0⟩, ⟨96, 0, 0, 0⟩, ⟨-84, 0, 0, 0⟩, ⟨0, 54, -96, 0⟩],
  [⟨-408, 0, 0, 0⟩, ⟨12, 0, 0, 0⟩, ⟨-84, 0, 0, 0⟩, ⟨156, 0, 0, 0⟩, ⟨0, -90, 84, 0⟩],
  [⟨-128, 240, -403, 672⟩, ⟨0, -66, 12, 0⟩, ⟨0, 54, -96, 0⟩, ⟨0, -90, 84, 0⟩, ⟨32, 0, 79, -108⟩]
]
def blk2_gs : List ℤ := [9, 24, 5184, 1]
def blk3_B : List (List (ℤ × List Sym3)) := [[(1, [.A, .M, .M]), (-1, [.A, .P, .P]), (-1, [.M, .M, .A]), (1, [.P, .P, .A])], [(1, [.M, .A, .P]), (-1, [.P, .A, .M])], [(1, [.A, .A, .M]), (-1, [.A, .A, .P]), (-1, [.M, .A, .A]), (1, [.P, .A, .A])]]
def blk3_X : List (List Q4Int) := [
  [⟨13, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, -13, 0, 0⟩],
  [⟨0, 0, 0, 0⟩, ⟨4, 0, 0, 0⟩, ⟨0, 2, 0, 0⟩],
  [⟨0, -13, 0, 0⟩, ⟨0, 2, 0, 0⟩, ⟨0, 0, 14, 0⟩]
]
def blk3_gs : List ℤ := [117, 1]
def blk4_B : List (List (ℤ × List Sym3)) := [[(1, [.M, .A])], [(1, [.A, .P])], [(1, [.P, .A])], [(1, [.P, .P])], [(1, [.A, .A])]]
def blk4_Bm : List (List (ℤ × List Sym3)) := [[(1, [.P, .A])], [(1, [.A, .M])], [(1, [.M, .A])], [(1, [.M, .M])], [(1, [.A, .A])]]
def blk4_X : List (List Q4Int) := [
  [⟨753, 1434, -780, 1440⟩, ⟨-240, 0, 0, 0⟩, ⟨213, -1434, 780, -1440⟩, ⟨294, 0, 0, 0⟩, ⟨0, -243, -294, 0⟩],
  [⟨-240, 0, 0, 0⟩, ⟨810, 0, 0, 0⟩, ⟨-312, 0, 0, 0⟩, ⟨-744, 0, 0, 0⟩, ⟨0, -534, 744, 0⟩],
  [⟨213, -1434, 780, -1440⟩, ⟨-312, 0, 0, 0⟩, ⟨-327, 1434, -780, 1440⟩, ⟨300, 0, 0, 0⟩, ⟨0, 369, -300, 0⟩],
  [⟨294, 0, 0, 0⟩, ⟨-744, 0, 0, 0⟩, ⟨300, 0, 0, 0⟩, ⟨780, 0, 0, 0⟩, ⟨0, 447, -780, 0⟩],
  [⟨0, -243, -294, 0⟩, ⟨0, -534, 744, 0⟩, ⟨0, 369, -300, 0⟩, ⟨0, 447, -780, 0⟩, ⟨260, 0, 211, -894⟩]
]
def blk4_gs : List ℤ := [9, 54, 1620, 1]

def r3Residual : List (List Sym3 × Q4Int) :=
  let a0 := addPolyPairQ4 (Q4Int.ofInt 2880) none x3_3 x3_3 []
  let a1 := addPolyPairQ4 (Q4Int.ofInt 2880) none y3_3 y3_3 a0
  let a2 := assocAddQ4 [.A, .A, .A, .A, .A, .A] ⟨-3200, 0, 4160, 0⟩ a1
  let a3 := addGramBlockQ4 (-1) none blk0_X blk0_B a2
  let a4 := addGramBlockQ4 (-72) none blk1_X blk1_B a3
  let a5 := addGramBlockQ4 (-6) none blk2_X blk2_B a4
  let a6 := addGramBlockQ4 (-72) none blk3_X blk3_B a5
  let a7 := addGramBlockQ4 (-12) (some .P) blk4_X blk4_B a6
  let a8 := addGramBlockQ4 (-12) (some .M) blk4_X blk4_Bm a7
  a8

set_option maxRecDepth 16384 in
lemma r3Residual_zero : r3Residual.all (fun kv => kv.2.isZero) = true := by decide
lemma blk0_gs_pos : blk0_gs.all (fun g => decide (0 < g)) = true := by decide
def blk0_M1 : List (List Q4Int) := [
  [⟨-21352491, 39303360, -36180864, 54553608⟩, ⟨-1960812, -3174336, -6883200, 13417488⟩, ⟨26713602, -38108556, 30741048, -49865976⟩, ⟨47350776, -79270614, 71634786, -99495144⟩, ⟨5857722, -18105606, 17081640, -6470712⟩, ⟨-1587168, -4422006, 6708744, -2941218⟩],
  [⟨-1960812, -3174336, -6883200, 13417488⟩, ⟨-4947120, -5308416, 21196800, 7962624⟩, ⟨-22405752, 26410320, -7371360, 27267840⟩, ⟨-10253568, 13999752, -266136, 9693504⟩, ⟨-1596600, -3510936, 10467072, -1968768⟩, ⟨-2654208, 8124840, 3981312, -7420680⟩],
  [⟨26713602, -38108556, 30741048, -49865976⟩, ⟨-22405752, 26410320, -7371360, 27267840⟩, ⟨-41531724, 29537424, 4849200, 72210240⟩, ⟨-64008720, 116071284, -57343428, 41219448⟩, ⟨-25192428, 30396636, -10208280, 32852592⟩, ⟨13205160, -14888556, 13633920, -33608628⟩],
  [⟨47350776, -79270614, 71634786, -99495144⟩, ⟨-10253568, 13999752, -266136, 9693504⟩, ⟨-64008720, 116071284, -57343428, 41219448⟩, ⟨-117655652, 185035968, -143673256, 208038024⟩, ⟨-28964160, 30404820, -34626024, 84372036⟩, ⟨6999876, -5259852, 4846752, -15380352⟩],
  [⟨5857722, -18105606, 17081640, -6470712⟩, ⟨-1596600, -3510936, 10467072, -1968768⟩, ⟨-25192428, 30396636, -10208280, 32852592⟩, ⟨-28964160, 30404820, -34626024, 84372036⟩, ⟨-121164, 11537352, -19705836, 4704768⟩, ⟨-1755468, 4435236, -984384, -2394900⟩],
  [⟨-1587168, -4422006, 6708744, -2941218⟩, ⟨-2654208, 8124840, 3981312, -7420680⟩, ⟨13205160, -14888556, 13633920, -33608628⟩, ⟨6999876, -5259852, 4846752, -15380352⟩, ⟨-1755468, 4435236, -984384, -2394900⟩, ⟨4062420, 663552, -3710340, -3981312⟩]
]
def blk0_M2 : List (List Q4Int) := [
  [⟨-3369239058960, 5363614942560, -3562973624448, 5066458270848⟩, ⟨29287105369596, -44776618683336, 41107293883584, -61582239436896⟩, ⟨18814606964160, -28697306523876, 24408460712568, -36699607036944⟩, ⟨-1139309134668, 2461395032784, -4041241182792, 4350696084432⟩, ⟨2681807471280, -3466106341704, 2533229135424, -5053858588440⟩],
  [⟨29287105369596, -44776618683336, 41107293883584, -61582239436896⟩, ⟨-3029812558128, 255391344144, 5587895267640, 1713769671600⟩, ⟨8958417744948, -8369507361312, 9995080018746, -27290125691442⟩, ⟨15963366532536, -24247997238717, 22975717980753, -34848158395014⟩, ⟨-22388309341668, 35197199626590, -30791119718448, 43930658054394⟩],
  [⟨18814606964160, -28697306523876, 24408460712568, -36699607036944⟩, ⟨8958417744948, -8369507361312, 9995080018746, -27290125691442⟩, ⟨20074255232324, -29964142963224, 27486237066604, -42766125173028⟩, ⟨16619463781962, -29002795950888, 24617574666255, -28670550359049⟩, ⟨-14348653261938, 21611533838364, -18349803518472, 28221910446240⟩],
  [⟨-1139309134668, 2461395032784, -4041241182792, 4350696084432⟩, ⟨15963366532536, -24247997238717, 22975717980753, -34848158395014⟩, ⟨16619463781962, -29002795950888, 24617574666255, -28670550359049⟩, ⟨5794598695104, -7924866037416, 2341834686828, -5484495884040⟩, ⟨1230697516392, -2590275158730, 2175348042216, -1708963702002⟩],
  [⟨2681807471280, -3466106341704, 2533229135424, -5053858588440⟩, ⟨-22388309341668, 35197199626590, -30791119718448, 43930658054394⟩, ⟨-14348653261938, 21611533838364, -18349803518472, 28221910446240⟩, ⟨1230697516392, -2590275158730, 2175348042216, -1708963702002⟩, ⟨-1733053170852, 2607518303352, -2526929294220, 4022711206920⟩]
]
def blk0_M3 : List (List Q4Int) := [
  [⟨-19665443101969218850055241, 29865960140678674677798732, -25669217102632799250525276, 38897949866908174341739632⟩, ⟨-12922392046834616005869448, 19530357745124935968418263, -16691280472682578685774234, 25511282795801836269411990⟩, ⟨67542678422141440818489, -126143810580739993077525, 78967153415481490556643, -65386863202163162065644⟩, ⟨0, 0, 0, 0⟩],
  [⟨-12922392046834616005869448, 19530357745124935968418263, -16691280472682578685774234, 25511282795801836269411990⟩, ⟨-9085541118582158924075328, 13770014698478551299091360, -11814853629249159395620569, 17968577406899619199448600⟩, ⟨-423811325821967646610956, 685018501353191175638817, -638648467108520256837183, 872670279972320251406997⟩, ⟨0, 0, 0, 0⟩],
  [⟨67542678422141440818489, -126143810580739993077525, 78967153415481490556643, -65386863202163162065644⟩, ⟨-423811325821967646610956, 685018501353191175638817, -638648467108520256837183, 872670279972320251406997⟩, ⟨-376280589887666308228653, 594301801755613948262832, -475818716693900870981820, 668410420334033050949256⟩, ⟨0, 0, 0, 0⟩],
  [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩]
]
def blk0_M4 : List (List Q4Int) := [
  [⟨119474900672318753698596169328401490723884666379600, -181332856739481630403899404984456523233567347705512, 155690366743329731155137025018664640218443081849564, -236187405293939796548882750295141745266042339862032⟩, ⟨90666428369740815201949702492228261616783673852756, -137582633707824242426866597173533065471163874114582, 118093702646969898274441375147570872633021169931016, -179212351008478130547894253992602236085826999569400⟩, ⟨0, 0, 0, 0⟩],
  [⟨90666428369740815201949702492228261616783673852756, -137582633707824242426866597173533065471163874114582, 118093702646969898274441375147570872633021169931016, -179212351008478130547894253992602236085826999569400⟩, ⟨68791316853912121213433298586766532735581937057291, -104380065508355356738195538819899567124902421891886, 89606175504239065273947126996301118042913499784700, -135999642554611222802924553738342392425175510779134⟩, ⟨0, 0, 0, 0⟩],
  [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩]
]

private def q4HeadPos (tLo tHi tD : ℤ) : List (List Q4Int) → Bool
  | (a :: _) :: _ => a.isPosOn tLo tHi tD
  | _ => false

private def q4Step1 (g : ℤ) : List (List Q4Int) → Option (List (List Q4Int))
  | (a :: row) :: rest => q4SchurRows g a row row rest
  | _ => none

private lemma q4SchurPSD_step {tLo tHi tD g : ℤ} {gs : List ℤ} {X Y : List (List Q4Int)}
    (hp : q4HeadPos tLo tHi tD X = true) (hs : q4Step1 g X = some Y) :
    q4SchurPSD tLo tHi tD (g :: gs) X = q4SchurPSD tLo tHi tD gs Y := by
  rcases X with _ | ⟨_ | ⟨a, row⟩, rest⟩
  · simp [q4HeadPos] at hp
  · simp [q4HeadPos] at hp
  · simp only [q4HeadPos] at hp
    simp only [q4Step1] at hs
    simp only [q4SchurPSD, hp, ↓reduceIte, hs]

private lemma blk0_p0 : q4HeadPos tLo tHi tD blk0_X = true := by decide
private lemma blk0_p1 : q4HeadPos tLo tHi tD blk0_M1 = true := by decide
private lemma blk0_p2 : q4HeadPos tLo tHi tD blk0_M2 = true := by decide
private lemma blk0_p3 : q4HeadPos tLo tHi tD blk0_M3 = true := by decide
private lemma blk0_step0 : q4Step1 27 blk0_X = some blk0_M1 := by decide
private lemma blk0_step1 : q4Step1 432 blk0_M1 = some blk0_M2 := by decide
private lemma blk0_step2 : q4Step1 1296 blk0_M2 = some blk0_M3 := by decide
private lemma blk0_step3 : q4Step1 3 blk0_M3 = some blk0_M4 := by decide
private lemma blk0_step4 : q4SchurPSD tLo tHi tD [1] blk0_M4 = true := by decide

lemma blk0_psd : q4SchurPSD tLo tHi tD blk0_gs blk0_X = true := by
  unfold blk0_gs
  rw [q4SchurPSD_step blk0_p0 blk0_step0,
      q4SchurPSD_step blk0_p1 blk0_step1,
      q4SchurPSD_step blk0_p2 blk0_step2,
      q4SchurPSD_step blk0_p3 blk0_step3]
  exact blk0_step4
lemma blk1_gs_pos : blk1_gs.all (fun g => decide (0 < g)) = true := by decide
lemma blk1_psd : q4SchurPSD tLo tHi tD blk1_gs blk1_X = true := by decide
lemma blk2_gs_pos : blk2_gs.all (fun g => decide (0 < g)) = true := by decide
lemma blk2_psd : q4SchurPSD tLo tHi tD blk2_gs blk2_X = true := by decide
lemma blk3_gs_pos : blk3_gs.all (fun g => decide (0 < g)) = true := by decide
lemma blk3_psd : q4SchurPSD tLo tHi tD blk3_gs blk3_X = true := by decide
lemma blk4_gs_pos : blk4_gs.all (fun g => decide (0 < g)) = true := by decide
lemma blk4_psd : q4SchurPSD tLo tHi tD blk4_gs blk4_X = true := by decide

end SexticC3CertData

/-! ## Section 3: Main Sextic Theorems (`c₃*` Exact Closure & `23/48` Dual Wall) -/

section SexticMain

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma V3_sym3_decomp {A P M : Matrix n n ℂ} (hPM : P * M = 0) (hMP : M * P = 0) :
    let V := A + Complex.I • (P - M)
    V * V * V = evalPoly3 A P M SexticC3CertData.x3_3 + Complex.I • evalPoly3 A P M SexticC3CertData.y3_3 := by
  intro V
  have hV2 : V * V = (A * A - P * P - M * M) + Complex.I • (A * P - A * M + P * A - M * A) := by
    simp only [V, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, hPM, hMP, sub_zero, zero_sub]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring_nf; simp [Complex.I_sq]; ring
  rw [hV2]
  have hX : (A * A - P * P - M * M) * A - (A * P - A * M + P * A - M * A) * (P - M) =
      evalPoly3 A P M SexticC3CertData.x3_3 := by
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
      hPM, hMP, Matrix.mul_zero, SexticC3CertData.x3_3, evalPoly3, matWord3, evalSym3,
      Matrix.mul_one, add_zero]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    norm_num; ring
  have hY : (A * A - P * P - M * M) * (P - M) + (A * P - A * M + P * A - M * A) * A =
      evalPoly3 A P M SexticC3CertData.y3_3 := by
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
      hPM, hMP, Matrix.mul_zero, SexticC3CertData.y3_3, evalPoly3, matWord3, evalSym3,
      Matrix.mul_one, add_zero]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    norm_num; ring
  rw [← hX, ← hY]
  simp only [V, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring_nf; simp [Complex.I_sq]; ring

private lemma x3_3_herm {A P M : Matrix n n ℂ} (hA : Aᴴ = A) (hP : Pᴴ = P) (hM : Mᴴ = M) :
    (evalPoly3 A P M SexticC3CertData.x3_3)ᴴ = evalPoly3 A P M SexticC3CertData.x3_3 := by
  simp only [SexticC3CertData.x3_3, evalPoly3, matWord3, evalSym3, Matrix.mul_one, add_zero,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hA, hP, hM,
    Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  norm_num; ring

private lemma y3_3_herm {A P M : Matrix n n ℂ} (hA : Aᴴ = A) (hP : Pᴴ = P) (hM : Mᴴ = M) :
    (evalPoly3 A P M SexticC3CertData.y3_3)ᴴ = evalPoly3 A P M SexticC3CertData.y3_3 := by
  simp only [SexticC3CertData.y3_3, evalPoly3, matWord3, evalSym3, Matrix.mul_one, add_zero,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hA, hP, hM,
    Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  norm_num; ring

/-- **Exact Sextic Jordan-Split NC-SOS Bound (`c₃* = (73 - 13√13) / 54`):**
For EVERY finite `n`, EVERY PSD `A ≥ 0`, and EVERY Hermitian `B`,
`((73 - 13 √13) / 54) * Re tr(A⁶) ≤ ‖(A + i B)³‖_F²`. -/
theorem sextic_jordan_exact_c3star_inequality {n : Type u} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.IsHermitian) :
    let A3 := A * A * A
    let V := A + Complex.I • B
    ((73 - 13 * Real.sqrt 13) / 54 : ℝ) * ((A3 * A3).trace).re ≤ frobSq (V * V * V) := by
  intro A3 V
  obtain ⟨P, M, hP, hM, hPM_sub, hPM, hMP⟩ := hermitian_jordan_split hB
  let R := psdSqrt hA
  let SP := psdSqrt hP
  let SM := psdSqrt hM
  have hRh : Rᴴ = R := (psdSqrt_isHermitian hA).eq
  have hSPh : SPᴴ = SP := (psdSqrt_isHermitian hP).eq
  have hSMh : SMᴴ = SM := (psdSqrt_isHermitian hM).eq
  have hR2 : R * R = A := psdSqrt_mul_self hA
  have hSP2 : SP * SP = P := psdSqrt_mul_self hP
  have hSM2 : SM * SM = M := psdSqrt_mul_self hM
  have hAh : Aᴴ = A := hA.isHermitian.eq
  have hPh : Pᴴ = P := hP.isHermitian.eq
  have hMh : Mᴴ = M := hM.isHermitian.eq
  let t : ℝ := Real.sqrt ((Real.sqrt 13 - 1) / 6)
  have hs13_lo : (36055512754639892 / 10000000000000000 : ℝ) < Real.sqrt 13 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs13_hi : Real.sqrt 13 < (36055512754639893 / 10000000000000000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have ht2 : t ^ 2 = (Real.sqrt 13 - 1) / 6 := Real.sq_sqrt (by linarith)
  have ht : 3 * t ^ 4 + t ^ 2 - 1 = 0 := by
    have h4 : t ^ 4 = ((Real.sqrt 13 - 1) / 6) ^ 2 := by
      calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = ((Real.sqrt 13 - 1) / 6) ^ 2 := by rw [ht2]
    nlinarith [h13, ht2, h4]
  have ht_lo : (SexticC3CertData.tLo : ℝ) ≤ (SexticC3CertData.tD : ℝ) * t := by
    have hlt : (6589829632931832 / 10000000000000000 : ℝ) < t := by
      dsimp only [t]; rw [Real.lt_sqrt (by norm_num)]; linarith
    dsimp only [SexticC3CertData.tLo, SexticC3CertData.tD]; push_cast; linarith
  have ht_hi : (SexticC3CertData.tD : ℝ) * t ≤ (SexticC3CertData.tHi : ℝ) := by
    have hlt : t < (6589829632931833 / 10000000000000000 : ℝ) := by
      dsimp only [t]; rw [Real.sqrt_lt' (by norm_num)]; linarith
    dsimp only [SexticC3CertData.tHi, SexticC3CertData.tD]; push_cast; linarith
  have hD_pos : (0 : ℝ) < (SexticC3CertData.tD : ℝ) := by
    dsimp only [SexticC3CertData.tD]; norm_num
  have hLo0 : (0 : ℝ) ≤ (SexticC3CertData.tLo : ℝ) := by
    dsimp only [SexticC3CertData.tLo]; norm_num
  have hc3_eq : ((73 - 13 * Real.sqrt 13) / 54 : ℝ) = (10 / 9 : ℝ) + (-13 / 9 : ℝ) * t ^ 2 := by
    linarith [ht2]
  have hVeq : V = A + Complex.I • (P - M) := by dsimp only [V]; rw [hPM_sub]
  have hfrob : frobSq (V * V * V) =
      reTrMul (evalPoly3 A P M SexticC3CertData.x3_3) (evalPoly3 A P M SexticC3CertData.x3_3) +
      reTrMul (evalPoly3 A P M SexticC3CertData.y3_3) (evalPoly3 A P M SexticC3CertData.y3_3) := by
    rw [hVeq, V3_sym3_decomp hPM hMP, frobSq_herm_add_I (x3_3_herm hAh hPh hMh) (y3_3_herm hAh hPh hMh)]
    rfl
  have hzero : evalAssocQ4 t (trWord3 A P M) SexticC3CertData.r3Residual = 0 :=
    evalAssocQ4_zero_of_all_zero t (trWord3 A P M) _ SexticC3CertData.r3Residual_zero
  unfold SexticC3CertData.r3Residual at hzero
  have hS2P : ∀ sQ : Sym3, some Sym3.P = some sQ → SP * SP = evalSym3 A P M sQ := by
    rintro _ ⟨⟩; exact hSP2
  have hS2M : ∀ sQ : Sym3, some Sym3.M = some sQ → SM * SM = evalSym3 A P M sQ := by
    rintro _ ⟨⟩; exact hSM2
  have hS2N : ∀ sQ : Sym3, (none : Option Sym3) = some sQ → SP * SP = evalSym3 A P M sQ := by
    intro _ h; cases h
  rw [evalAssocQ4_addGramBlockQ4 hRh hSMh hR2 hAh hPh hMh hPM hMP _ _ hS2M,
      evalAssocQ4_addGramBlockQ4 hRh hSPh hR2 hAh hPh hMh hPM hMP _ _ hS2P,
      evalAssocQ4_addGramBlockQ4 hRh hSPh hR2 hAh hPh hMh hPM hMP _ _ hS2N,
      evalAssocQ4_addGramBlockQ4 hRh hSPh hR2 hAh hPh hMh hPM hMP _ _ hS2N,
      evalAssocQ4_addGramBlockQ4 hRh hSPh hR2 hAh hPh hMh hPM hMP _ _ hS2N,
      evalAssocQ4_addGramBlockQ4 hRh hSPh hR2 hAh hPh hMh hPM hMP _ _ hS2N,
      evalAssocQ4_assocAddQ4,
      evalAssocQ4_addPolyPairQ4 hRh hSPh hR2 hAh hPh hMh hPM hMP _ _ hS2N,
      evalAssocQ4_addPolyPairQ4 hRh hSPh hR2 hAh hPh hMh hPM hMP _ _ hS2N] at hzero
  simp only [evalAssocQ4, Q4Int.eval, Q4Int.ofInt] at hzero
  have hA6 : ((A3 * A3).trace).re = trWord3 A P M [.A, .A, .A, .A, .A, .A] := by
    simp [trWord3, matWord3, evalSym3, A3, Matrix.mul_assoc]
  have hpsd0 := q4SchurPSD_gram_nonneg ht hD_pos hLo0 ht_lo ht_hi _ _
    (SexticC3CertData.blk0_B.map (fun p => evalPoly3 A P M p)) SexticC3CertData.blk0_gs_pos SexticC3CertData.blk0_psd
  have hpsd1 := q4SchurPSD_gram_nonneg ht hD_pos hLo0 ht_lo ht_hi _ _
    (SexticC3CertData.blk1_B.map (fun p => evalPoly3 A P M p)) SexticC3CertData.blk1_gs_pos SexticC3CertData.blk1_psd
  have hpsd2 := q4SchurPSD_gram_nonneg ht hD_pos hLo0 ht_lo ht_hi _ _
    (SexticC3CertData.blk2_B.map (fun p => evalPoly3 A P M p)) SexticC3CertData.blk2_gs_pos SexticC3CertData.blk2_psd
  have hpsd3 := q4SchurPSD_gram_nonneg ht hD_pos hLo0 ht_lo ht_hi _ _
    (SexticC3CertData.blk3_B.map (fun p => evalPoly3 A P M p)) SexticC3CertData.blk3_gs_pos SexticC3CertData.blk3_psd
  have hpsd4P := q4SchurPSD_gram_nonneg ht hD_pos hLo0 ht_lo ht_hi _ _
    (SexticC3CertData.blk4_B.map (fun p => R * evalPoly3 A P M p * SP)) SexticC3CertData.blk4_gs_pos SexticC3CertData.blk4_psd
  have hpsd4M := q4SchurPSD_gram_nonneg ht hD_pos hLo0 ht_lo ht_hi _ _
    (SexticC3CertData.blk4_Bm.map (fun p => R * evalPoly3 A P M p * SM)) SexticC3CertData.blk4_gs_pos SexticC3CertData.blk4_psd
  push_cast at hzero
  ring_nf at hzero
  rw [hc3_eq, hA6, hfrob]
  linarith

private def dualGramEntry144 (i j : Fin 13) : ℤ :=
  match i.val, j.val with
  | 0, 0 => 144
  | 0, 1 | 1, 0 | 0, 3 | 3, 0 | 0, 6 | 6, 0 => 60
  | 1, 1 | 6, 6 => 30
  | 1, 3 | 3, 1 | 1, 6 | 6, 1 | 3, 3 | 3, 6 | 6, 3 | 4, 4 => 25
  | 7, 7 | 11, 11 => 60
  | 7, 12 | 12, 7 | 11, 12 | 12, 11 | 12, 12 => 30
  | _, _ => 0

private lemma sexticDualMoment144_eq_dualGramEntry144 :
    ∀ i j : Fin 13,
      sexticDualMoment144 (rbCycRevCanon ((rbWeight6Word i).reverse ++ rbWeight6Word j)) =
        dualGramEntry144 i j := by
  decide

private def orbitA6 : List RBLetter :=
  [.R, .R, .R, .R, .R, .R, .R, .R, .R, .R, .R, .R]
private def orbitA4B2 : List RBLetter :=
  [.R, .R, .R, .R, .R, .R, .R, .R, .B, .B]
private def orbitA2B4 : List RBLetter :=
  [.R, .R, .R, .R, .B, .B, .B, .B]
private def orbitAB2AB2 : List RBLetter :=
  [.R, .R, .B, .B, .R, .R, .B, .B]
private def orbitB6 : List RBLetter :=
  [.B, .B, .B, .B, .B, .B]
private def orbitR3B2RB2 : List RBLetter :=
  [.R, .R, .R, .B, .B, .R, .B, .B]

private lemma sexticDualMoment144_indicator_decomp :
    ∀ i j : Fin 13,
      let o := rbCycRevCanon ((rbWeight6Word i).reverse ++ rbWeight6Word j)
      sexticDualMoment144 o =
        (if o = orbitA6 then (144 : ℤ) else 0)
        + 60 * (if o = orbitA4B2 then 1 else 0)
        + 30 * (if o = orbitA2B4 then 1 else 0)
        + 25 * (if o = orbitAB2AB2 then 1 else 0)
        + 30 * (if o = orbitB6 then 1 else 0)
        + 25 * (if o = orbitR3B2RB2 then 1 else 0) := by
  decide

private lemma sexticDual144_obj_eq :
    sexticDualMoment144 (rbCycRevCanon [.R, .R, .R, .R, .R, .R, .R, .R, .R, .R, .R, .R])
      - 2 * sexticDualMoment144 (rbCycRevCanon [.R, .R, .R, .R, .R, .R, .R, .R, .B, .B])
      + 2 * sexticDualMoment144 (rbCycRevCanon [.R, .R, .R, .R, .R, .R, .B, .R, .R, .B])
      + 3 * sexticDualMoment144 (rbCycRevCanon [.R, .R, .R, .R, .B, .R, .R, .R, .R, .B])
      + 3 * sexticDualMoment144 (rbCycRevCanon [.R, .R, .B, .B, .R, .R, .B, .B])
      - 2 * sexticDualMoment144 (rbCycRevCanon [.R, .R, .R, .R, .B, .B, .B, .B])
      + 2 * sexticDualMoment144 (rbCycRevCanon [.R, .R, .B, .B, .B, .R, .R, .B])
      + sexticDualMoment144 (rbCycRevCanon [.B, .B, .B, .B, .B, .B]) = 69 := by
  decide

private lemma fin13_sum (f : Fin 13 → ℝ) :
    (∑ i : Fin 13, f i) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + f 12))))))))))) = _
  ring

private lemma even_5var_sos (z0 z1 z3 z4 z6 : ℂ) :
    ((star z0 * z0).re + (5 / 12 : ℝ) * (star z0 * z1).re
      + (5 / 12 : ℝ) * (star z0 * z3).re + (5 / 12 : ℝ) * (star z0 * z6).re)
    + ((5 / 12 : ℝ) * (star z1 * z0).re + (5 / 24 : ℝ) * (star z1 * z1).re
      + (25 / 144 : ℝ) * (star z1 * z3).re + (25 / 144 : ℝ) * (star z1 * z6).re)
    + ((5 / 12 : ℝ) * (star z3 * z0).re + (25 / 144 : ℝ) * (star z3 * z1).re
      + (25 / 144 : ℝ) * (star z3 * z3).re + (25 / 144 : ℝ) * (star z3 * z6).re)
    + (25 / 144 : ℝ) * (star z4 * z4).re
    + ((5 / 12 : ℝ) * (star z6 * z0).re + (25 / 144 : ℝ) * (star z6 * z1).re
      + (25 / 144 : ℝ) * (star z6 * z3).re + (5 / 24 : ℝ) * (star z6 * z6).re) =
      Complex.normSq (z0 + (5 / 12 : ℂ) * (z1 + z3 + z6))
      + (5 / 144 : ℝ) * Complex.normSq z1
      + (25 / 144 : ℝ) * Complex.normSq z4
      + (5 / 144 : ℝ) * Complex.normSq z6 := by
  simp only [Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.add_re, Complex.add_im,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

private lemma odd_3var_sos (u7 u11 u12 : ℂ) :
    ((5 / 12 : ℝ) * (star u7 * u7).re + (5 / 24 : ℝ) * (star u7 * u12).re)
    + ((5 / 12 : ℝ) * (star u11 * u11).re + (5 / 24 : ℝ) * (star u11 * u12).re)
    + ((5 / 24 : ℝ) * (star u12 * u7).re + (5 / 24 : ℝ) * (star u12 * u11).re
      + (5 / 24 : ℝ) * (star u12 * u12).re) =
      (5 / 12 : ℝ) * Complex.normSq (u7 + (1 / 2 : ℂ) * u12)
      + (5 / 12 : ℝ) * Complex.normSq (u11 + (1 / 2 : ℂ) * u12) := by
  simp only [Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.add_re, Complex.add_im,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.one_re, Complex.one_im]
  ring

private lemma dual_even_rows_sum (v : Fin 13 → ℂ) :
    let row (i : Fin 13) : ℝ :=
      ∑ j : Fin 13, (dualGramEntry144 i j : ℝ) / 144 * (star (v i) * v j).re
    row 0 + row 1 + row 2 + row 3 + row 4 + row 5 + row 6 =
      Complex.normSq (v 0 + (5 / 12 : ℂ) * (v 1 + v 3 + v 6))
      + (5 / 144 : ℝ) * Complex.normSq (v 1)
      + (25 / 144 : ℝ) * Complex.normSq (v 4)
      + (5 / 144 : ℝ) * Complex.normSq (v 6) := by
  intro row
  have hr0 : row 0 = (star (v 0) * v 0).re + (5 / 12 : ℝ) * (star (v 0) * v 1).re
      + (5 / 12 : ℝ) * (star (v 0) * v 3).re + (5 / 12 : ℝ) * (star (v 0) * v 6).re := by
    dsimp only [row]; rw [fin13_sum]; norm_num [dualGramEntry144]
  have hr1 : row 1 = (5 / 12 : ℝ) * (star (v 1) * v 0).re + (5 / 24 : ℝ) * (star (v 1) * v 1).re
      + (25 / 144 : ℝ) * (star (v 1) * v 3).re + (25 / 144 : ℝ) * (star (v 1) * v 6).re := by
    dsimp only [row]; rw [fin13_sum]; norm_num [dualGramEntry144]
  have hr2 : row 2 = 0 := by
    dsimp only [row]; rw [fin13_sum]; norm_num [dualGramEntry144]
  have hr3 : row 3 = (5 / 12 : ℝ) * (star (v 3) * v 0).re + (25 / 144 : ℝ) * (star (v 3) * v 1).re
      + (25 / 144 : ℝ) * (star (v 3) * v 3).re + (25 / 144 : ℝ) * (star (v 3) * v 6).re := by
    dsimp only [row]; rw [fin13_sum]; norm_num [dualGramEntry144]
  have hr4 : row 4 = (25 / 144 : ℝ) * (star (v 4) * v 4).re := by
    dsimp only [row]; rw [fin13_sum]; norm_num [dualGramEntry144]
  have hr5 : row 5 = 0 := by
    dsimp only [row]; rw [fin13_sum]; norm_num [dualGramEntry144]
  have hr6 : row 6 = (5 / 12 : ℝ) * (star (v 6) * v 0).re + (25 / 144 : ℝ) * (star (v 6) * v 1).re
      + (25 / 144 : ℝ) * (star (v 6) * v 3).re + (5 / 24 : ℝ) * (star (v 6) * v 6).re := by
    dsimp only [row]; rw [fin13_sum]; norm_num [dualGramEntry144]
  rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6]
  have he := even_5var_sos (v 0) (v 1) (v 3) (v 4) (v 6)
  linarith

private lemma dual_odd_rows_sum (v : Fin 13 → ℂ) :
    let row (i : Fin 13) : ℝ :=
      ∑ j : Fin 13, (dualGramEntry144 i j : ℝ) / 144 * (star (v i) * v j).re
    row 7 + row 8 + row 9 + row 10 + row 11 + row 12 =
      (5 / 12 : ℝ) * Complex.normSq (v 7 + (1 / 2 : ℂ) * v 12)
      + (5 / 12 : ℝ) * Complex.normSq (v 11 + (1 / 2 : ℂ) * v 12) := by
  intro row
  have hr7 : row 7 = (5 / 12 : ℝ) * (star (v 7) * v 7).re + (5 / 24 : ℝ) * (star (v 7) * v 12).re := by
    dsimp only [row]; rw [fin13_sum]; norm_num [dualGramEntry144]
  have hr8 : row 8 = 0 := by
    dsimp only [row]; rw [fin13_sum]; norm_num [dualGramEntry144]
  have hr9 : row 9 = 0 := by
    dsimp only [row]; rw [fin13_sum]; norm_num [dualGramEntry144]
  have hr10 : row 10 = 0 := by
    dsimp only [row]; rw [fin13_sum]; norm_num [dualGramEntry144]
  have hr11 : row 11 = (5 / 12 : ℝ) * (star (v 11) * v 11).re + (5 / 24 : ℝ) * (star (v 11) * v 12).re := by
    dsimp only [row]; rw [fin13_sum]; norm_num [dualGramEntry144]
  have hr12 : row 12 = (5 / 24 : ℝ) * (star (v 12) * v 7).re + (5 / 24 : ℝ) * (star (v 12) * v 11).re
      + (5 / 24 : ℝ) * (star (v 12) * v 12).re := by
    dsimp only [row]; rw [fin13_sum]; norm_num [dualGramEntry144]
  rw [hr7, hr8, hr9, hr10, hr11, hr12]
  have ho := odd_3var_sos (v 7) (v 11) (v 12)
  linarith

private lemma sextic_dual_13x13_sos_identity (v : Fin 13 → ℂ) :
    (∑ i : Fin 13, ∑ j : Fin 13,
        sexticDualMoment ((rbWeight6Word i).reverse ++ rbWeight6Word j) * (star (v i) * v j).re) =
      Complex.normSq (v 0 + (5 / 12 : ℂ) * (v 1 + v 3 + v 6))
      + (5 / 144 : ℝ) * Complex.normSq (v 1)
      + (25 / 144 : ℝ) * Complex.normSq (v 4)
      + (5 / 144 : ℝ) * Complex.normSq (v 6)
      + (5 / 12 : ℝ) * Complex.normSq (v 7 + (1 / 2 : ℂ) * v 12)
      + (5 / 12 : ℝ) * Complex.normSq (v 11 + (1 / 2 : ℂ) * v 12) := by
  have hrew : ∀ i j : Fin 13,
      sexticDualMoment ((rbWeight6Word i).reverse ++ rbWeight6Word j) =
        (dualGramEntry144 i j : ℝ) / 144 := by
    intro i j
    unfold sexticDualMoment
    rw [sexticDualMoment144_eq_dualGramEntry144 i j]
  simp_rw [hrew]
  rw [fin13_sum]
  have he := dual_even_rows_sum v
  have ho := dual_odd_rows_sum v
  dsimp only at he ho
  linarith

/-- **Full `13 × 13` Unsplit Degree-6 Dual Pseudo-Moment Ceiling (`23/48`):**
Over ALL 13 weight-6 words in `(R, B)` (`w(R) = 1, w(B) = 2`), setting the 8 `(A, B)`-orbit
pseudo-moments to `(1, 5/12, 0, 0, 5/24, 0, 25/144, 5/24)`, the single non-`(A, B)` orbit
`t_{R³ B² R B²} = 25/144`, and all other non-`(A, B)` and odd-`B` orbits to `0` yields:
1. Dual objective value `23 / 48`;
2. Positive semidefiniteness of the entire real-symmetric `13 × 13` Gram matrix over ALL
   complex vectors `v : Fin 13 → ℂ` (via an exact 6-square Hermitian factorization). -/
theorem sextic_unsplit_23_48_dual_ceiling :
    (sexticDualMoment [.R, .R, .R, .R, .R, .R, .R, .R, .R, .R, .R, .R]
      - 2 * sexticDualMoment [.R, .R, .R, .R, .R, .R, .R, .R, .B, .B]
      + 2 * sexticDualMoment [.R, .R, .R, .R, .R, .R, .B, .R, .R, .B]
      + 3 * sexticDualMoment [.R, .R, .R, .R, .B, .R, .R, .R, .R, .B]
      + 3 * sexticDualMoment [.R, .R, .B, .B, .R, .R, .B, .B]
      - 2 * sexticDualMoment [.R, .R, .R, .R, .B, .B, .B, .B]
      + 2 * sexticDualMoment [.R, .R, .B, .B, .B, .R, .R, .B]
      + sexticDualMoment [.B, .B, .B, .B, .B, .B] = 23 / 48)
    ∧ (∀ v : Fin 13 → ℂ,
        0 ≤ ∑ i : Fin 13, ∑ j : Fin 13,
          sexticDualMoment ((rbWeight6Word i).reverse ++ rbWeight6Word j) * (star (v i) * v j).re) := by
  refine ⟨?_, ?_⟩
  · unfold sexticDualMoment
    have hq := congrArg (fun z : ℤ => (z : ℝ)) sexticDual144_obj_eq
    push_cast at hq
    linarith
  · intro v
    rw [sextic_dual_13x13_sos_identity v]
    have h0 := Complex.normSq_nonneg (v 0 + (5 / 12 : ℂ) * (v 1 + v 3 + v 6))
    have h1 := Complex.normSq_nonneg (v 1)
    have h4 := Complex.normSq_nonneg (v 4)
    have h6 := Complex.normSq_nonneg (v 6)
    have h7 := Complex.normSq_nonneg (v 7 + (1 / 2 : ℂ) * v 12)
    have h11 := Complex.normSq_nonneg (v 11 + (1 / 2 : ℂ) * v 12)
    linarith

/-- **Full Complex `13`-Word Formal Weak-Duality Impossibility for Unsplit Degree-6 NC-SOS (`c ≤ 23 / 48`):**
For ANY `c : ℝ` and ANY finite list `ps : List (Fin 13 → ℂ)` of arbitrary complex linear combinations
of ALL 13 weight-6 words in `(R, B)` (`w(R) = 1, w(B) = 2`), if the cyclic-reversal `Re tr` expansion
of `∑_{p ∈ ps} p^* p` matches `‖(R² + i B)³‖_F² - c Re tr(R¹²)` on every weight-12 orbit, then
`c ≤ 23 / 48`. Zero real-coefficient, `B ↦ -B`, or reversal-parity restrictions are assumed. -/
theorem sextic_unsplit_23_48_sos_impossibility (c : ℝ) (ps : List (Fin 13 → ℂ))
    (hmatch : ∀ u : List RBLetter,
      (ps.map fun p => ∑ i : Fin 13, ∑ j : Fin 13,
        if rbCycRevCanon ((rbWeight6Word i).reverse ++ rbWeight6Word j) = rbCycRevCanon u
        then (star (p i) * p j).re else 0).sum =
      sexticTargetCoeff c (rbCycRevCanon u)) :
    c ≤ 23 / 48 := by
  have hlist_nonneg : ∀ (l : List (Fin 13 → ℂ)) (f : (Fin 13 → ℂ) → ℝ),
      (∀ x ∈ l, 0 ≤ f x) → 0 ≤ (l.map f).sum := by
    intro l f hf
    induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (hf hd (by simp)) (ih fun x hx => hf x (by simp [hx]))
  have hmap_add : ∀ (l : List (Fin 13 → ℂ)) (f g : (Fin 13 → ℂ) → ℝ),
      (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
    intro l f g
    induction l with
    | nil => simp
    | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hmap_mul : ∀ (l : List (Fin 13 → ℂ)) (k : ℝ) (f : (Fin 13 → ℂ) → ℝ),
      (l.map fun x => k * f x).sum = k * (l.map f).sum := by
    intro l k f
    induction l with
    | nil => simp
    | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  let S (p : Fin 13 → ℂ) (O : List RBLetter) : ℝ :=
    ∑ i : Fin 13, ∑ j : Fin 13,
      if rbCycRevCanon ((rbWeight6Word i).reverse ++ rbWeight6Word j) = O
      then (star (p i) * p j).re else 0
  have hp_decomp : ∀ p : Fin 13 → ℂ,
      (∑ i : Fin 13, ∑ j : Fin 13,
          sexticDualMoment ((rbWeight6Word i).reverse ++ rbWeight6Word j) * (star (p i) * p j).re) =
        S p orbitA6
        + (5 / 12 : ℝ) * S p orbitA4B2
        + (5 / 24 : ℝ) * S p orbitA2B4
        + (25 / 144 : ℝ) * S p orbitAB2AB2
        + (5 / 24 : ℝ) * S p orbitB6
        + (25 / 144 : ℝ) * S p orbitR3B2RB2 := by
    intro p
    simp only [S, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hq := congrArg (fun z : ℤ => (z : ℝ)) (sexticDualMoment144_indicator_decomp i j)
    have hdm : sexticDualMoment ((rbWeight6Word i).reverse ++ rbWeight6Word j) =
        (if rbCycRevCanon ((rbWeight6Word i).reverse ++ rbWeight6Word j) = orbitA6 then (1 : ℝ) else 0)
        + (5 / 12 : ℝ) * (if rbCycRevCanon ((rbWeight6Word i).reverse ++ rbWeight6Word j) = orbitA4B2 then 1 else 0)
        + (5 / 24 : ℝ) * (if rbCycRevCanon ((rbWeight6Word i).reverse ++ rbWeight6Word j) = orbitA2B4 then 1 else 0)
        + (25 / 144 : ℝ) * (if rbCycRevCanon ((rbWeight6Word i).reverse ++ rbWeight6Word j) = orbitAB2AB2 then 1 else 0)
        + (5 / 24 : ℝ) * (if rbCycRevCanon ((rbWeight6Word i).reverse ++ rbWeight6Word j) = orbitB6 then 1 else 0)
        + (25 / 144 : ℝ) * (if rbCycRevCanon ((rbWeight6Word i).reverse ++ rbWeight6Word j) = orbitR3B2RB2 then 1 else 0) := by
      unfold sexticDualMoment
      rw [hq]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero, Int.cast_ofNat]
      split_ifs <;> norm_num
    rw [hdm]
    set z : ℝ := (star (p i) * p j).re
    set o := rbCycRevCanon ((rbWeight6Word i).reverse ++ rbWeight6Word j)
    split_ifs <;> ring
  have hsum_nonneg :
      0 ≤ (ps.map fun p =>
        S p orbitA6
        + (5 / 12 : ℝ) * S p orbitA4B2
        + (5 / 24 : ℝ) * S p orbitA2B4
        + (25 / 144 : ℝ) * S p orbitAB2AB2
        + (5 / 24 : ℝ) * S p orbitB6
        + (25 / 144 : ℝ) * S p orbitR3B2RB2).sum := by
    refine hlist_nonneg ps _ fun p _ => ?_
    rw [← hp_decomp p]
    exact sextic_unsplit_23_48_dual_ceiling.2 p
  have hsum_lin :
      (ps.map fun p =>
        S p orbitA6
        + (5 / 12 : ℝ) * S p orbitA4B2
        + (5 / 24 : ℝ) * S p orbitA2B4
        + (25 / 144 : ℝ) * S p orbitAB2AB2
        + (5 / 24 : ℝ) * S p orbitB6
        + (25 / 144 : ℝ) * S p orbitR3B2RB2).sum =
      (ps.map fun p => S p orbitA6).sum
      + (5 / 12 : ℝ) * (ps.map fun p => S p orbitA4B2).sum
      + (5 / 24 : ℝ) * (ps.map fun p => S p orbitA2B4).sum
      + (25 / 144 : ℝ) * (ps.map fun p => S p orbitAB2AB2).sum
      + (5 / 24 : ℝ) * (ps.map fun p => S p orbitB6).sum
      + (25 / 144 : ℝ) * (ps.map fun p => S p orbitR3B2RB2).sum := by
    rw [hmap_add, hmap_add, hmap_add, hmap_add, hmap_add,
      hmap_mul, hmap_mul, hmap_mul, hmap_mul, hmap_mul]
  have hcA6 : rbCycRevCanon orbitA6 = orbitA6 := by decide
  have hcA4B2 : rbCycRevCanon orbitA4B2 = orbitA4B2 := by decide
  have hcA2B4 : rbCycRevCanon orbitA2B4 = orbitA2B4 := by decide
  have hcAB2AB2 : rbCycRevCanon orbitAB2AB2 = orbitAB2AB2 := by decide
  have hcB6 : rbCycRevCanon orbitB6 = orbitB6 := by decide
  have hcR3B2RB2 : rbCycRevCanon orbitR3B2RB2 = orbitR3B2RB2 := by decide
  have h0 : (ps.map fun p => S p orbitA6).sum = 1 - c := by
    have h := hmatch orbitA6; rw [hcA6] at h; exact h
  have h1 : (ps.map fun p => S p orbitA4B2).sum = -2 := by
    have h := hmatch orbitA4B2; rw [hcA4B2] at h; exact h
  have h2 : (ps.map fun p => S p orbitA2B4).sum = -2 := by
    have h := hmatch orbitA2B4; rw [hcA2B4] at h; exact h
  have h3 : (ps.map fun p => S p orbitAB2AB2).sum = 3 := by
    have h := hmatch orbitAB2AB2; rw [hcAB2AB2] at h; exact h
  have h4 : (ps.map fun p => S p orbitB6).sum = 1 := by
    have h := hmatch orbitB6; rw [hcB6] at h; exact h
  have h5 : (ps.map fun p => S p orbitR3B2RB2).sum = 0 := by
    have h := hmatch orbitR3B2RB2; rw [hcR3B2RB2] at h; exact h
  rw [hsum_lin, h0, h1, h2, h3, h4, h5] at hsum_nonneg
  linarith

end SexticMain

/-! ## Concrete Non-Vacuity Witnesses -/

/-- All 8 target keys of `sexticTargetCoeff` and all 6 dual-moment keys of `sexticDualMoment144`
are canonical fixed points of `rbCycRevCanon`. -/
example :
    rbCycRevCanon [.R, .R, .R, .R, .R, .R, .R, .R, .R, .R, .R, .R] = [.R, .R, .R, .R, .R, .R, .R, .R, .R, .R, .R, .R]
    ∧ rbCycRevCanon [.R, .R, .R, .R, .R, .R, .R, .R, .B, .B] = [.R, .R, .R, .R, .R, .R, .R, .R, .B, .B]
    ∧ rbCycRevCanon [.R, .R, .R, .R, .R, .R, .B, .R, .R, .B] = [.R, .R, .R, .R, .R, .R, .B, .R, .R, .B]
    ∧ rbCycRevCanon [.R, .R, .R, .R, .B, .R, .R, .R, .R, .B] = [.R, .R, .R, .R, .B, .R, .R, .R, .R, .B]
    ∧ rbCycRevCanon [.R, .R, .R, .R, .B, .B, .B, .B] = [.R, .R, .R, .R, .B, .B, .B, .B]
    ∧ rbCycRevCanon [.R, .R, .B, .R, .R, .B, .B, .B] = [.R, .R, .B, .R, .R, .B, .B, .B]
    ∧ rbCycRevCanon [.R, .R, .B, .B, .R, .R, .B, .B] = [.R, .R, .B, .B, .R, .R, .B, .B]
    ∧ rbCycRevCanon [.B, .B, .B, .B, .B, .B] = [.B, .B, .B, .B, .B, .B]
    ∧ rbCycRevCanon [.R, .R, .R, .B, .B, .R, .B, .B] = [.R, .R, .R, .B, .B, .R, .B, .B] := by
  decide

/-- Non-vacuity witness: the paper's actual 4-square `23/48` unsplit NC-SOS identity (Theorem 3(i))
satisfies the exact `hmatch` hypothesis of `sextic_unsplit_23_48_sos_impossibility` for EVERY
`u : List RBLetter` (yielding `23 / 48 ≤ 23 / 48`). -/
example : (23 / 48 : ℝ) ≤ 23 / 48 := by
  let s48 : ℝ := Real.sqrt 48
  let s32 : ℝ := Real.sqrt (3 / 2)
  have hs48_sq : s48 * s48 = 48 := Real.mul_self_sqrt (by norm_num)
  have hs32_sq : s32 * s32 = 3 / 2 := Real.mul_self_sqrt (by norm_num)
  let p1 : Fin 13 → ℂ := fun i =>
    match i.val with
    | 0 => ((5 / s48 : ℝ) : ℂ)
    | 3 => ((-12 / s48 : ℝ) : ℂ)
    | _ => 0
  let p2 : Fin 13 → ℂ := fun i =>
    match i.val with
    | 7 => (1 / 2 : ℂ)
    | 9 => (-1 : ℂ)
    | 11 => (1 / 2 : ℂ)
    | 12 => (-1 : ℂ)
    | _ => 0
  let p3 : Fin 13 → ℂ := fun i => if i.val = 9 then (s32 : ℂ) else 0
  let p4 : Fin 13 → ℂ := fun i => if i.val = 8 then (2 : ℂ) else 0
  have hmatch : ∀ u : List RBLetter,
      ([p1, p2, p3, p4].map fun p => ∑ i : Fin 13, ∑ j : Fin 13,
        if rbCycRevCanon ((rbWeight6Word i).reverse ++ rbWeight6Word j) = rbCycRevCanon u
        then (star (p i) * p j).re else 0).sum =
      sexticTargetCoeff (23 / 48) (rbCycRevCanon u) := by
    intro u
    set O := rbCycRevCanon u
    have hp1 : (∑ i : Fin 13, ∑ j : Fin 13,
        if rbCycRevCanon ((rbWeight6Word i).reverse ++ rbWeight6Word j) = O
        then (star (p1 i) * p1 j).re else 0) =
        (if [.R, .R, .R, .R, .R, .R, .R, .R, .R, .R, .R, .R] = O then (25 / 48 : ℝ) else 0)
        + (if [.R, .R, .R, .R, .R, .R, .R, .R, .B, .B] = O then (-5 / 2 : ℝ) else 0)
        + (if [.R, .R, .B, .B, .R, .R, .B, .B] = O then (3 : ℝ) else 0) := by
      have h00 : rbCycRevCanon ((rbWeight6Word 0).reverse ++ rbWeight6Word 0) = [.R, .R, .R, .R, .R, .R, .R, .R, .R, .R, .R, .R] := by decide
      have h03 : rbCycRevCanon ((rbWeight6Word 0).reverse ++ rbWeight6Word 3) = [.R, .R, .R, .R, .R, .R, .R, .R, .B, .B] := by decide
      have h30 : rbCycRevCanon ((rbWeight6Word 3).reverse ++ rbWeight6Word 0) = [.R, .R, .R, .R, .R, .R, .R, .R, .B, .B] := by decide
      have h33 : rbCycRevCanon ((rbWeight6Word 3).reverse ++ rbWeight6Word 3) = [.R, .R, .B, .B, .R, .R, .B, .B] := by decide
      rw [fin13_sum]
      simp_rw [fin13_sum]
      simp only [p1, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
        show (3 : Fin 13).val = 3 from rfl, show (4 : Fin 13).val = 4 from rfl,
        show (5 : Fin 13).val = 5 from rfl, show (6 : Fin 13).val = 6 from rfl,
        show (7 : Fin 13).val = 7 from rfl, show (8 : Fin 13).val = 8 from rfl,
        show (9 : Fin 13).val = 9 from rfl, show (10 : Fin 13).val = 10 from rfl,
        show (11 : Fin 13).val = 11 from rfl, show (12 : Fin 13).val = 12 from rfl,
        star_zero, zero_mul, mul_zero, Complex.zero_re, ite_self, add_zero,
        h00, h03, h30, h33, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      have h55 : (5 / s48) * (5 / s48) = (25 / 48 : ℝ) := by
        rw [div_mul_div_comm, hs48_sq]; norm_num
      have h512 : (5 / s48) * (-12 / s48) = (-5 / 4 : ℝ) := by
        rw [div_mul_div_comm, hs48_sq]; norm_num
      have h125 : (-12 / s48) * (5 / s48) = (-5 / 4 : ℝ) := by
        rw [div_mul_div_comm, hs48_sq]; norm_num
      have h1212 : (-12 / s48) * (-12 / s48) = (3 : ℝ) := by
        rw [div_mul_div_comm, hs48_sq]; norm_num
      rw [h55, h512, h125, h1212]
      split_ifs <;> ring
    have hp2 : (∑ i : Fin 13, ∑ j : Fin 13,
        if rbCycRevCanon ((rbWeight6Word i).reverse ++ rbWeight6Word j) = O
        then (star (p2 i) * p2 j).re else 0) =
        (if [.R, .R, .R, .R, .R, .R, .R, .R, .B, .B] = O then (1 / 2 : ℝ) else 0)
        + (if [.R, .R, .R, .R, .R, .R, .B, .R, .R, .B] = O then (-2 : ℝ) else 0)
        + (if [.R, .R, .R, .R, .B, .R, .R, .R, .R, .B] = O then (3 / 2 : ℝ) else 0)
        + (if [.R, .R, .R, .R, .B, .B, .B, .B] = O then (-2 : ℝ) else 0)
        + (if [.R, .R, .B, .R, .R, .B, .B, .B] = O then (2 : ℝ) else 0)
        + (if [.B, .B, .B, .B, .B, .B] = O then (1 : ℝ) else 0) := by
      have h77 : rbCycRevCanon ((rbWeight6Word 7).reverse ++ rbWeight6Word 7) = [.R, .R, .R, .R, .R, .R, .R, .R, .B, .B] := by decide
      have h79 : rbCycRevCanon ((rbWeight6Word 7).reverse ++ rbWeight6Word 9) = [.R, .R, .R, .R, .R, .R, .B, .R, .R, .B] := by decide
      have h711 : rbCycRevCanon ((rbWeight6Word 7).reverse ++ rbWeight6Word 11) = [.R, .R, .R, .R, .B, .R, .R, .R, .R, .B] := by decide
      have h712 : rbCycRevCanon ((rbWeight6Word 7).reverse ++ rbWeight6Word 12) = [.R, .R, .R, .R, .B, .B, .B, .B] := by decide
      have h97 : rbCycRevCanon ((rbWeight6Word 9).reverse ++ rbWeight6Word 7) = [.R, .R, .R, .R, .R, .R, .B, .R, .R, .B] := by decide
      have h99 : rbCycRevCanon ((rbWeight6Word 9).reverse ++ rbWeight6Word 9) = [.R, .R, .R, .R, .B, .R, .R, .R, .R, .B] := by decide
      have h911 : rbCycRevCanon ((rbWeight6Word 9).reverse ++ rbWeight6Word 11) = [.R, .R, .R, .R, .R, .R, .B, .R, .R, .B] := by decide
      have h912 : rbCycRevCanon ((rbWeight6Word 9).reverse ++ rbWeight6Word 12) = [.R, .R, .B, .R, .R, .B, .B, .B] := by decide
      have h117 : rbCycRevCanon ((rbWeight6Word 11).reverse ++ rbWeight6Word 7) = [.R, .R, .R, .R, .B, .R, .R, .R, .R, .B] := by decide
      have h119 : rbCycRevCanon ((rbWeight6Word 11).reverse ++ rbWeight6Word 9) = [.R, .R, .R, .R, .R, .R, .B, .R, .R, .B] := by decide
      have h1111 : rbCycRevCanon ((rbWeight6Word 11).reverse ++ rbWeight6Word 11) = [.R, .R, .R, .R, .R, .R, .R, .R, .B, .B] := by decide
      have h1112 : rbCycRevCanon ((rbWeight6Word 11).reverse ++ rbWeight6Word 12) = [.R, .R, .R, .R, .B, .B, .B, .B] := by decide
      have h127 : rbCycRevCanon ((rbWeight6Word 12).reverse ++ rbWeight6Word 7) = [.R, .R, .R, .R, .B, .B, .B, .B] := by decide
      have h129 : rbCycRevCanon ((rbWeight6Word 12).reverse ++ rbWeight6Word 9) = [.R, .R, .B, .R, .R, .B, .B, .B] := by decide
      have h1211 : rbCycRevCanon ((rbWeight6Word 12).reverse ++ rbWeight6Word 11) = [.R, .R, .R, .R, .B, .B, .B, .B] := by decide
      have h1212 : rbCycRevCanon ((rbWeight6Word 12).reverse ++ rbWeight6Word 12) = [.B, .B, .B, .B, .B, .B] := by decide
      rw [fin13_sum]
      simp_rw [fin13_sum]
      simp only [p2, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
        show (3 : Fin 13).val = 3 from rfl, show (4 : Fin 13).val = 4 from rfl,
        show (5 : Fin 13).val = 5 from rfl, show (6 : Fin 13).val = 6 from rfl,
        show (7 : Fin 13).val = 7 from rfl, show (8 : Fin 13).val = 8 from rfl,
        show (9 : Fin 13).val = 9 from rfl, show (10 : Fin 13).val = 10 from rfl,
        show (11 : Fin 13).val = 11 from rfl, show (12 : Fin 13).val = 12 from rfl,
        star_zero, zero_mul, mul_zero, Complex.zero_re, ite_self, add_zero, zero_add,
        h77, h79, h711, h712, h97, h99, h911, h912, h117, h119, h1111, h1112, h127, h129, h1211, h1212]
      norm_num
      split_ifs <;> ring
    have hp3 : (∑ i : Fin 13, ∑ j : Fin 13,
        if rbCycRevCanon ((rbWeight6Word i).reverse ++ rbWeight6Word j) = O
        then (star (p3 i) * p3 j).re else 0) =
        (if [.R, .R, .R, .R, .B, .R, .R, .R, .R, .B] = O then (3 / 2 : ℝ) else 0) := by
      have h99 : rbCycRevCanon ((rbWeight6Word 9).reverse ++ rbWeight6Word 9) = [.R, .R, .R, .R, .B, .R, .R, .R, .R, .B] := by decide
      rw [fin13_sum]; simp_rw [fin13_sum]
      simp only [p3, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
        show (3 : Fin 13).val = 3 from rfl, show (4 : Fin 13).val = 4 from rfl,
        show (5 : Fin 13).val = 5 from rfl, show (6 : Fin 13).val = 6 from rfl,
        show (7 : Fin 13).val = 7 from rfl, show (8 : Fin 13).val = 8 from rfl,
        show (9 : Fin 13).val = 9 from rfl, show (10 : Fin 13).val = 10 from rfl,
        show (11 : Fin 13).val = 11 from rfl, show (12 : Fin 13).val = 12 from rfl,
        ↓reduceIte, OfNat.zero_ne_ofNat,
        show (1 : ℕ) ≠ 9 by decide, show (2 : ℕ) ≠ 9 by decide, show (3 : ℕ) ≠ 9 by decide,
        show (4 : ℕ) ≠ 9 by decide, show (5 : ℕ) ≠ 9 by decide, show (6 : ℕ) ≠ 9 by decide,
        show (7 : ℕ) ≠ 9 by decide, show (8 : ℕ) ≠ 9 by decide, show (10 : ℕ) ≠ 9 by decide,
        show (11 : ℕ) ≠ 9 by decide, show (12 : ℕ) ≠ 9 by decide,
        star_zero, zero_mul, mul_zero, Complex.zero_re, ite_self, add_zero, zero_add,
        h99, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, hs32_sq]
    have hp4 : (∑ i : Fin 13, ∑ j : Fin 13,
        if rbCycRevCanon ((rbWeight6Word i).reverse ++ rbWeight6Word j) = O
        then (star (p4 i) * p4 j).re else 0) =
        (if [.R, .R, .R, .R, .R, .R, .B, .R, .R, .B] = O then (4 : ℝ) else 0) := by
      have h88 : rbCycRevCanon ((rbWeight6Word 8).reverse ++ rbWeight6Word 8) = [.R, .R, .R, .R, .R, .R, .B, .R, .R, .B] := by decide
      rw [fin13_sum]; simp_rw [fin13_sum]
      simp only [p4, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
        show (3 : Fin 13).val = 3 from rfl, show (4 : Fin 13).val = 4 from rfl,
        show (5 : Fin 13).val = 5 from rfl, show (6 : Fin 13).val = 6 from rfl,
        show (7 : Fin 13).val = 7 from rfl, show (8 : Fin 13).val = 8 from rfl,
        show (9 : Fin 13).val = 9 from rfl, show (10 : Fin 13).val = 10 from rfl,
        show (11 : Fin 13).val = 11 from rfl, show (12 : Fin 13).val = 12 from rfl,
        ↓reduceIte, OfNat.zero_ne_ofNat,
        show (1 : ℕ) ≠ 8 by decide, show (2 : ℕ) ≠ 8 by decide, show (3 : ℕ) ≠ 8 by decide,
        show (4 : ℕ) ≠ 8 by decide, show (5 : ℕ) ≠ 8 by decide, show (6 : ℕ) ≠ 8 by decide,
        show (7 : ℕ) ≠ 8 by decide, show (9 : ℕ) ≠ 8 by decide, show (10 : ℕ) ≠ 8 by decide,
        show (11 : ℕ) ≠ 8 by decide, show (12 : ℕ) ≠ 8 by decide,
        star_zero, zero_mul, mul_zero, Complex.zero_re, ite_self, add_zero, zero_add, h88]
      norm_num
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hp1, hp2, hp3, hp4]
    by_cases h1 : O = [.R, .R, .R, .R, .R, .R, .R, .R, .R, .R, .R, .R]
    · rw [h1]; norm_num [sexticTargetCoeff]
    by_cases h2 : O = [.R, .R, .R, .R, .R, .R, .R, .R, .B, .B]
    · rw [h2]; norm_num [sexticTargetCoeff]
    by_cases h3 : O = [.R, .R, .R, .R, .R, .R, .B, .R, .R, .B]
    · rw [h3]; norm_num [sexticTargetCoeff]
    by_cases h4 : O = [.R, .R, .R, .R, .B, .R, .R, .R, .R, .B]
    · rw [h4]; norm_num [sexticTargetCoeff]
    by_cases h5 : O = [.R, .R, .R, .R, .B, .B, .B, .B]
    · rw [h5]; norm_num [sexticTargetCoeff]
    by_cases h6 : O = [.R, .R, .B, .R, .R, .B, .B, .B]
    · rw [h6]; norm_num [sexticTargetCoeff]
    by_cases h7 : O = [.R, .R, .B, .B, .R, .R, .B, .B]
    · rw [h7]; norm_num [sexticTargetCoeff]
    by_cases h8 : O = [.B, .B, .B, .B, .B, .B]
    · rw [h8]; norm_num [sexticTargetCoeff]
    have hRHS : sexticTargetCoeff (23 / 48) O = 0 := by
      generalize O = w at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
      unfold sexticTargetCoeff
      split
      · exact False.elim (h1 rfl)
      · exact False.elim (h2 rfl)
      · exact False.elim (h3 rfl)
      · exact False.elim (h4 rfl)
      · exact False.elim (h5 rfl)
      · exact False.elim (h6 rfl)
      · exact False.elim (h7 rfl)
      · exact False.elim (h8 rfl)
      · rfl
    rw [hRHS]
    simp only [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6,
      Ne.symm h7, Ne.symm h8, ↓reduceIte]
    norm_num
  exact sextic_unsplit_23_48_sos_impossibility (23 / 48) [p1, p2, p3, p4] hmatch

example : ((73 - 13 * Real.sqrt 13) / 54 : ℝ) *
    (((1 : Matrix (Fin 2) (Fin 2) ℂ) * 1 * 1 * (1 * 1 * 1)).trace).re ≤
    frobSq ((1 + Complex.I • (0 : Matrix (Fin 2) (Fin 2) ℂ)) *
      (1 + Complex.I • 0) * (1 + Complex.I • 0)) :=
  sextic_jordan_exact_c3star_inequality Matrix.PosSemidef.one Matrix.isHermitian_zero

example :
    sexticDualMoment [.R, .R, .R, .R, .R, .R, .R, .R, .R, .R, .R, .R]
      - 2 * sexticDualMoment [.R, .R, .R, .R, .R, .R, .R, .R, .B, .B]
      + 2 * sexticDualMoment [.R, .R, .R, .R, .R, .R, .B, .R, .R, .B]
      + 3 * sexticDualMoment [.R, .R, .R, .R, .B, .R, .R, .R, .R, .B]
      + 3 * sexticDualMoment [.R, .R, .B, .B, .R, .R, .B, .B]
      - 2 * sexticDualMoment [.R, .R, .R, .R, .B, .B, .B, .B]
      + 2 * sexticDualMoment [.R, .R, .B, .B, .B, .R, .R, .B]
      + sexticDualMoment [.B, .B, .B, .B, .B, .B] = 23 / 48 :=
  sextic_unsplit_23_48_dual_ceiling.1

end AccretiveNCSOS

