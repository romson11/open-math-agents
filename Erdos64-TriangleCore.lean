import Mathlib.Tactic

/-! A finite certificate that every independent triangle replacement on the
specified 1,890-vertex cubic core has a cycle whose expansion interval contains
32. The JSON verifier additionally builds actual expanded cycles. -/
namespace Erdos64Retry

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

private def base : Array (List (Nat × Nat)) := #[
  [(1, 0), (17, 0), (125, 0)],
  [(0, 0), (2, 0), (28, 0)],
  [(1, 0), (3, 0), (115, 0)],
  [(2, 0), (4, 0), (70, 0)],
  [(3, 0), (5, 0), (95, 0)],
  [(4, 0), (6, 0), (40, 0)],
  [(5, 0), (7, 4), (121, 7)],
  [(6, 11), (8, 12), (20, 0)],
  [(7, 3), (9, 11), (81, 0)],
  [(8, 4), (10, 0), (62, 7)],
  [(9, 0), (11, 0), (109, 0)],
  [(10, 0), (12, 2), (32, 1)],
  [(11, 13), (13, 10), (69, 0)],
  [(12, 5), (14, 0), (24, 8)],
  [(13, 0), (15, 0), (119, 0)],
  [(14, 0), (16, 0), (84, 0)],
  [(15, 0), (17, 0), (75, 0)],
  [(0, 0), (16, 0), (18, 0)],
  [(17, 0), (19, 0), (35, 0)],
  [(18, 0), (20, 0), (46, 0)],
  [(7, 0), (19, 0), (21, 0)],
  [(20, 0), (22, 6), (88, 14)],
  [(21, 9), (23, 1), (113, 0)],
  [(22, 14), (24, 13), (58, 0)],
  [(13, 7), (23, 2), (25, 0)],
  [(24, 0), (26, 0), (38, 0)],
  [(25, 0), (27, 0), (99, 0)],
  [(26, 0), (28, 0), (80, 0)],
  [(1, 0), (27, 0), (29, 0)],
  [(28, 0), (30, 0), (50, 0)],
  [(29, 0), (31, 0), (87, 0)],
  [(30, 0), (32, 0), (42, 0)],
  [(11, 14), (31, 0), (33, 4)],
  [(32, 11), (34, 0), (102, 4)],
  [(33, 0), (35, 0), (93, 0)],
  [(18, 0), (34, 0), (36, 0)],
  [(35, 0), (37, 0), (53, 0)],
  [(36, 0), (38, 11), (64, 5)],
  [(25, 0), (37, 4), (39, 9)],
  [(38, 6), (40, 13), (106, 0)],
  [(5, 0), (39, 2), (41, 7)],
  [(40, 8), (42, 9), (76, 0)],
  [(31, 0), (41, 6), (43, 13)],
  [(42, 2), (44, 12), (56, 0)],
  [(43, 3), (45, 4), (117, 0)],
  [(44, 11), (46, 0), (98, 7)],
  [(19, 0), (45, 0), (47, 0)],
  [(46, 0), (48, 10), (68, 6)],
  [(47, 5), (49, 0), (105, 2)],
  [(48, 0), (50, 0), (60, 0)],
  [(29, 0), (49, 0), (51, 0)],
  [(50, 0), (52, 0), (120, 0)],
  [(51, 0), (53, 13), (111, 1)],
  [(36, 0), (52, 2), (54, 11)],
  [(53, 4), (55, 1), (71, 0)],
  [(54, 14), (56, 0), (82, 3)],
  [(43, 0), (55, 0), (57, 0)],
  [(56, 0), (58, 0), (124, 0)],
  [(23, 0), (57, 0), (59, 0)],
  [(58, 0), (60, 10), (94, 9)],
  [(49, 0), (59, 5), (61, 1)],
  [(60, 14), (62, 6), (74, 0)],
  [(9, 8), (61, 9), (63, 0)],
  [(62, 0), (64, 0), (116, 0)],
  [(37, 10), (63, 0), (65, 11)],
  [(64, 4), (66, 0), (86, 14)],
  [(65, 0), (67, 0), (123, 0)],
  [(66, 0), (68, 12), (78, 5)],
  [(47, 9), (67, 3), (69, 0)],
  [(12, 0), (68, 0), (70, 0)],
  [(3, 0), (69, 0), (71, 0)],
  [(54, 0), (70, 0), (72, 0)],
  [(71, 0), (73, 13), (89, 4)],
  [(72, 2), (74, 0), (100, 10)],
  [(61, 0), (73, 0), (75, 0)],
  [(16, 0), (74, 0), (76, 0)],
  [(41, 0), (75, 0), (77, 0)],
  [(76, 0), (78, 6), (112, 11)],
  [(67, 10), (77, 9), (79, 0)],
  [(78, 0), (80, 0), (92, 0)],
  [(27, 0), (79, 0), (81, 0)],
  [(8, 0), (80, 0), (82, 0)],
  [(55, 12), (81, 0), (83, 1)],
  [(82, 14), (84, 0), (104, 1)],
  [(15, 0), (83, 0), (85, 0)],
  [(84, 0), (86, 5), (96, 6)],
  [(65, 1), (85, 10), (87, 0)],
  [(30, 0), (86, 0), (88, 0)],
  [(21, 1), (87, 0), (89, 6)],
  [(72, 11), (88, 9), (90, 0)],
  [(89, 0), (91, 0), (107, 0)],
  [(90, 0), (92, 3), (118, 5)],
  [(79, 0), (91, 12), (93, 8)],
  [(34, 0), (92, 7), (94, 8)],
  [(59, 6), (93, 7), (95, 0)],
  [(4, 0), (94, 0), (96, 0)],
  [(85, 9), (95, 0), (97, 8)],
  [(96, 7), (98, 13), (110, 0)],
  [(45, 8), (97, 2), (99, 0)],
  [(26, 0), (98, 0), (100, 0)],
  [(73, 5), (99, 0), (101, 12)],
  [(100, 3), (102, 13), (122, 0)],
  [(33, 11), (101, 2), (103, 0)],
  [(102, 0), (104, 0), (114, 0)],
  [(83, 14), (103, 0), (105, 4)],
  [(48, 13), (104, 11), (106, 0)],
  [(39, 0), (105, 0), (107, 0)],
  [(90, 0), (106, 0), (108, 0)],
  [(107, 0), (109, 0), (125, 0)],
  [(10, 0), (108, 0), (110, 0)],
  [(97, 0), (109, 0), (111, 0)],
  [(52, 14), (110, 0), (112, 5)],
  [(77, 4), (111, 10), (113, 0)],
  [(22, 0), (112, 0), (114, 0)],
  [(103, 0), (113, 0), (115, 0)],
  [(2, 0), (114, 0), (116, 0)],
  [(63, 0), (115, 0), (117, 0)],
  [(44, 0), (116, 0), (118, 0)],
  [(91, 10), (117, 0), (119, 12)],
  [(14, 0), (118, 3), (120, 10)],
  [(51, 0), (119, 5), (121, 9)],
  [(6, 8), (120, 6), (122, 0)],
  [(101, 0), (121, 0), (123, 0)],
  [(66, 0), (122, 0), (124, 0)],
  [(57, 0), (123, 0), (125, 0)],
  [(0, 0), (108, 0), (124, 0)]
]

def adjacent (u v : Nat) : Bool :=
  u < 1890 && v < 1890 &&
    ((base[u / 15]?).getD []).any (fun e =>
      v / 15 == e.1 && v % 15 == (u % 15 + e.2) % 15)

def cycleOK (c : List Nat) : Bool :=
  decide (3 ≤ c.length) && decide c.Nodup &&
    (c.zip (c.drop 1 ++ c.take 1)).all (fun p => adjacent p.1 p.2)

def hits (marked : Finset Nat) (c : List Nat) : Nat := (c.toFinset ∩ marked).card

def HasWindow (marked : Finset Nat) : Prop :=
  ∃ c : List Nat, cycleOK c = true ∧ c.length + hits marked c ≤ 32 ∧
    32 ≤ c.length + 2 * hits marked c

private def Low (marked : Finset Nat) (c : List Nat) : Prop :=
  c.length + 2 * hits marked c ≤ 30

private theorem hitLength (marked : Finset Nat) (c : List Nat) :
    hits marked c ≤ c.length :=
  le_trans (Finset.card_le_card Finset.inter_subset_left) c.toFinset_card_le

private theorem hitCover {marked : Finset Nat} {c a b : List Nat}
    (h : c.toFinset ⊆ a.toFinset ∪ b.toFinset) :
    hits marked c ≤ hits marked a + hits marked b := by
  have h' : c.toFinset ∩ marked ⊆
        (a.toFinset ∩ marked) ∪ (b.toFinset ∩ marked) := by
    rw [← Finset.union_inter_distrib_right]
    intro x hx
    exact Finset.mem_inter.mpr ⟨h (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩
  exact le_trans (Finset.card_le_card h') (Finset.card_union_le _ _)

private theorem forceLow {marked : Finset Nat} (absent : ¬ HasWindow marked)
    {c : List Nat} (ok : cycleOK c = true) (ev : c.length % 2 = 0)
    (bound : c.length + hits marked c ≤ 32) : Low marked c := by
  have h : ¬ 32 ≤ c.length + 2 * hits marked c :=
    fun bad => absent ⟨c, ok, bound, bad⟩
  unfold Low
  omega

private theorem leaf {marked : Finset Nat} (absent : ¬ HasWindow marked)
    {c : List Nat} (ok : cycleOK c = true) (n : c.length = 16) : Low marked c := by
  have h := hitLength marked c
  exact forceLow absent ok (by omega) (by omega)

private theorem combine {marked : Finset Nat} (absent : ¬ HasWindow marked)
    {c a b : List Nat} (ok : cycleOK c = true)
    (sizes : c.length = a.length + 2 ∧ c.length = b.length + 2 ∧ c.length % 2 = 0)
    (cover : c.toFinset ⊆ a.toFinset ∪ b.toFinset)
    (ha : Low marked a) (hb : Low marked b) : Low marked c := by
  obtain ⟨sa,sb,ev⟩ := sizes
  have h := hitCover (marked := marked) cover
  unfold Low at ha hb
  exact forceLow absent ok ev (by omega)

private def c0 : List Nat := [214, 229, 1264, 1279, 1299, 985, 1000, 1855, 1870, 865, 850, 655, 667, 1762, 1777, 1789]
private theorem ok0 : cycleOK c0 = true := by decide
private def c1 : List Nat := [37, 52, 1057, 1042, 1027, 1015, 1000, 1855, 1870, 865, 850, 655, 667, 1762, 1747, 1732]
private theorem ok1 : cycleOK c1 = true := by decide
private def c2 : List Nat := [37, 52, 1057, 1042, 1027, 1015, 1000, 985, 1299, 1279, 1264, 229, 214, 1789, 1777, 1762, 1747, 1732]
private theorem ok2 : cycleOK c2 = true := by decide
private theorem cover2 : c2.toFinset ⊆ c0.toFinset ∪ c1.toFinset := by decide
private def c3 : List Nat := [214, 229, 1264, 1249, 1565, 1584, 727, 742, 907, 897, 1416, 1408, 1385, 1367, 1777, 1789]
private theorem ok3 : cycleOK c3 = true := by decide
private def c4 : List Nat := [22, 37, 1732, 1747, 1762, 1777, 1367, 1385, 1408, 1416, 897, 907, 742, 757, 442, 427]
private theorem ok4 : cycleOK c4 = true := by decide
private def c5 : List Nat := [22, 37, 1732, 1747, 1762, 1777, 1789, 214, 229, 1264, 1249, 1565, 1584, 727, 742, 757, 442, 427]
private theorem ok5 : cycleOK c5 = true := by decide
private theorem cover5 : c5.toFinset ⊆ c3.toFinset ∪ c4.toFinset := by decide
private def c6 : List Nat := [22, 37, 52, 1057, 1042, 1027, 1015, 1000, 985, 1299, 1279, 1264, 1249, 1565, 1584, 727, 742, 757, 442, 427]
private theorem ok6 : cycleOK c6 = true := by decide
private theorem cover6 : c6.toFinset ⊆ c2.toFinset ∪ c5.toFinset := by decide
private def c7 : List Nat := [131, 142, 944, 959, 974, 985, 1000, 1015, 1027, 1042, 1057, 1072, 817, 833, 1241, 1226]
private theorem ok7 : cycleOK c7 = true := by decide
private def c8 : List Nat := [119, 131, 142, 944, 959, 974, 985, 1000, 1015, 1170, 1164, 1685, 1700, 335, 329, 314]
private theorem ok8 : cycleOK c8 = true := by decide
private def c9 : List Nat := [119, 131, 1226, 1241, 833, 817, 1072, 1057, 1042, 1027, 1015, 1170, 1164, 1685, 1700, 335, 329, 314]
private theorem ok9 : cycleOK c9 = true := by decide
private theorem cover9 : c9.toFinset ⊆ c7.toFinset ∪ c8.toFinset := by decide
private def c10 : List Nat := [748, 763, 778, 1813, 1822, 1837, 1522, 1535, 1550, 1715, 1730, 1745, 950, 935, 929, 913]
private theorem ok10 : cycleOK c10 = true := by decide
private def c11 : List Nat := [653, 665, 1760, 1745, 950, 935, 929, 913, 748, 763, 778, 793, 806, 817, 833, 848]
private theorem ok11 : cycleOK c11 = true := by decide
private def c12 : List Nat := [653, 665, 1760, 1745, 1730, 1715, 1550, 1535, 1522, 1837, 1822, 1813, 778, 793, 806, 817, 833, 848]
private theorem ok12 : cycleOK c12 = true := by decide
private theorem cover12 : c12.toFinset ⊆ c10.toFinset ∪ c11.toFinset := by decide
private def c13 : List Nat := [778, 793, 806, 817, 1072, 1057, 1042, 1027, 1015, 1170, 1164, 1685, 1700, 1715, 1550, 1535, 1522, 1837, 1822, 1813]
private theorem ok13 : cycleOK c13 = true := by decide
private theorem cover13 : c13.toFinset ⊆ c9.toFinset ∪ c12.toFinset := by decide
private def c14 : List Nat := [778, 793, 806, 817, 1072, 1057, 1042, 1027, 1015, 1000, 985, 1299, 1279, 1264, 1249, 1565, 1550, 1535, 1522, 1837, 1822, 1813]
private theorem ok14 : cycleOK c14 = true := by decide
private theorem cover14 : c14.toFinset ⊆ c6.toFinset ∪ c13.toFinset := by decide
private def c15 : List Nat := [400, 415, 430, 445, 760, 745, 910, 885, 1419, 1396, 511, 496, 1535, 1522, 1510, 1495]
private theorem ok15 : cycleOK c15 = true := by decide
private def c16 : List Nat := [161, 176, 492, 496, 511, 1396, 1419, 885, 910, 745, 760, 775, 790, 1676, 1661, 1646]
private theorem ok16 : cycleOK c16 = true := by decide
private def c17 : List Nat := [161, 176, 492, 496, 1535, 1522, 1510, 1495, 400, 415, 430, 445, 760, 775, 790, 1676, 1661, 1646]
private theorem ok17 : cycleOK c17 = true := by decide
private theorem cover17 : c17.toFinset ⊆ c15.toFinset ∪ c16.toFinset := by decide
private def c18 : List Nat := [102, 106, 301, 286, 271, 526, 511, 1396, 1419, 885, 910, 745, 760, 775, 1810, 1819]
private theorem ok18 : cycleOK c18 = true := by decide
private def c19 : List Nat := [102, 106, 301, 286, 271, 526, 511, 496, 492, 176, 161, 1646, 1661, 1676, 790, 775, 1810, 1819]
private theorem ok19 : cycleOK c19 = true := by decide
private theorem cover19 : c19.toFinset ⊆ c16.toFinset ∪ c18.toFinset := by decide
private def c20 : List Nat := [102, 106, 301, 286, 271, 526, 511, 496, 1535, 1522, 1510, 1495, 400, 415, 430, 445, 760, 775, 1810, 1819]
private theorem ok20 : cycleOK c20 = true := by decide
private theorem cover20 : c20.toFinset ⊆ c17.toFinset ∪ c19.toFinset := by decide
private def c21 : List Nat := [355, 368, 383, 398, 1493, 1478, 676, 691, 706, 1027, 1015, 1000, 1855, 1870, 865, 880]
private theorem ok21 : cycleOK c21 = true := by decide
private def c22 : List Nat := [355, 368, 383, 398, 1493, 1478, 676, 672, 1767, 1752, 957, 942, 921, 905, 895, 880]
private theorem ok22 : cycleOK c22 = true := by decide
private def c23 : List Nat := [672, 676, 691, 706, 1027, 1015, 1000, 1855, 1870, 865, 880, 895, 905, 921, 942, 957, 1752, 1767]
private theorem ok23 : cycleOK c23 = true := by decide
private theorem cover23 : c23.toFinset ⊆ c21.toFinset ∪ c22.toFinset := by decide
private def c24 : List Nat := [672, 676, 1478, 1465, 1442, 1286, 1271, 1256, 1240, 1225, 1210, 1195, 1390, 1372, 1782, 1767]
private theorem ok24 : cycleOK c24 = true := by decide
private def c25 : List Nat := [10, 25, 430, 415, 1210, 1225, 1240, 1256, 1271, 1286, 1442, 1465, 1660, 1645, 1630, 1885]
private theorem ok25 : cycleOK c25 = true := by decide
private def c26 : List Nat := [10, 25, 430, 415, 1210, 1195, 1390, 1372, 1782, 1767, 672, 676, 1478, 1465, 1660, 1645, 1630, 1885]
private theorem ok26 : cycleOK c26 = true := by decide
private theorem cover26 : c26.toFinset ⊆ c24.toFinset ∪ c25.toFinset := by decide
private def c27 : List Nat := [10, 25, 430, 415, 1210, 1195, 1390, 1372, 1782, 1767, 672, 676, 691, 706, 1027, 1015, 1000, 1855, 1870, 1885]
private theorem ok27 : cycleOK c27 = true := by decide
private theorem cover27 : c27.toFinset ⊆ c23.toFinset ∪ c26.toFinset := by decide
private def c28 : List Nat := [10, 25, 430, 415, 400, 1495, 1510, 1522, 1535, 496, 511, 526, 271, 286, 691, 706, 1027, 1015, 1000, 1855, 1870, 1885]
private theorem ok28 : cycleOK c28 = true := by decide
private theorem cover28 : c28.toFinset ⊆ c20.toFinset ∪ c27.toFinset := by decide
private def c29 : List Nat := [10, 25, 430, 415, 400, 1495, 1510, 1522, 1837, 1822, 1813, 778, 793, 806, 817, 1072, 1057, 1042, 1027, 1015, 1000, 1855, 1870, 1885]
private theorem ok29 : cycleOK c29 = true := by decide
private theorem cover29 : c29.toFinset ⊆ c14.toFinset ∪ c28.toFinset := by decide
private def c30 : List Nat := [176, 193, 203, 218, 1793, 1781, 1371, 1356, 1341, 1082, 1095, 1510, 1522, 1535, 496, 492]
private theorem ok30 : cycleOK c30 = true := by decide
private def c31 : List Nat := [176, 193, 203, 218, 1793, 1781, 1371, 1389, 1194, 1179, 1158, 1143, 618, 642, 477, 492]
private theorem ok31 : cycleOK c31 = true := by decide
private def c32 : List Nat := [477, 492, 496, 1535, 1522, 1510, 1095, 1082, 1341, 1356, 1371, 1389, 1194, 1179, 1158, 1143, 618, 642]
private theorem ok32 : cycleOK c32 = true := by decide
private theorem cover32 : c32.toFinset ⊆ c30.toFinset ∪ c31.toFinset := by decide
private def c33 : List Nat := [146, 161, 176, 193, 203, 218, 1793, 1781, 1371, 1389, 1397, 1420, 886, 911, 927, 933]
private theorem ok33 : cycleOK c33 = true := by decide
private def c34 : List Nat := [146, 161, 176, 492, 477, 642, 618, 1143, 1158, 1179, 1194, 1389, 1397, 1420, 886, 911, 927, 933]
private theorem ok34 : cycleOK c34 = true := by decide
private theorem cover34 : c34.toFinset ⊆ c31.toFinset ∪ c33.toFinset := by decide
private def c35 : List Nat := [146, 161, 176, 492, 496, 1535, 1522, 1510, 1095, 1082, 1341, 1356, 1371, 1389, 1397, 1420, 886, 911, 927, 933]
private theorem ok35 : cycleOK c35 = true := by decide
private theorem cover35 : c35.toFinset ⊆ c32.toFinset ∪ c34.toFinset := by decide
private def c36 : List Nat := [824, 825, 1233, 1249, 1264, 1279, 1450, 1435, 1420, 886, 911, 927, 1122, 1107, 1094, 1079]
private theorem ok36 : cycleOK c36 = true := by decide
private def c37 : List Nat := [645, 672, 676, 691, 706, 731, 746, 911, 927, 1122, 1107, 1094, 1079, 824, 825, 840]
private theorem ok37 : cycleOK c37 = true := by decide
private def c38 : List Nat := [645, 672, 676, 691, 706, 731, 746, 911, 886, 1420, 1435, 1450, 1279, 1264, 1249, 1233, 825, 840]
private theorem ok38 : cycleOK c38 = true := by decide
private theorem cover38 : c38.toFinset ⊆ c36.toFinset ∪ c37.toFinset := by decide
private def c39 : List Nat := [645, 672, 676, 691, 706, 1027, 1015, 1000, 985, 1299, 1279, 1264, 1249, 1233, 825, 840]
private theorem ok39 : cycleOK c39 = true := by decide
private def c40 : List Nat := [271, 286, 691, 676, 672, 645, 840, 825, 1233, 1249, 1565, 1550, 1535, 496, 511, 526]
private theorem ok40 : cycleOK c40 = true := by decide
private def c41 : List Nat := [271, 286, 691, 706, 1027, 1015, 1000, 985, 1299, 1279, 1264, 1249, 1565, 1550, 1535, 496, 511, 526]
private theorem ok41 : cycleOK c41 = true := by decide
private theorem cover41 : c41.toFinset ⊆ c39.toFinset ∪ c40.toFinset := by decide
private def c42 : List Nat := [271, 286, 691, 706, 731, 746, 911, 886, 1420, 1435, 1450, 1279, 1264, 1249, 1565, 1550, 1535, 496, 511, 526]
private theorem ok42 : cycleOK c42 = true := by decide
private theorem cover42 : c42.toFinset ⊆ c38.toFinset ∪ c41.toFinset := by decide
private def c43 : List Nat := [271, 286, 691, 706, 731, 746, 911, 886, 1420, 1397, 1389, 1371, 1356, 1341, 1082, 1095, 1510, 1522, 1535, 496, 511, 526]
private theorem ok43 : cycleOK c43 = true := by decide
private theorem cover43 : c43.toFinset ⊆ c35.toFinset ∪ c42.toFinset := by decide
private def c44 : List Nat := [271, 286, 301, 316, 1320, 1341, 1082, 1095, 1110, 915, 936, 951, 966, 556, 541, 526]
private theorem ok44 : cycleOK c44 = true := by decide
private def c45 : List Nat := [271, 286, 301, 316, 1320, 1341, 1356, 1371, 1781, 1793, 1803, 768, 783, 796, 541, 526]
private theorem ok45 : cycleOK c45 = true := by decide
private def c46 : List Nat := [541, 556, 966, 951, 936, 915, 1110, 1095, 1082, 1341, 1356, 1371, 1781, 1793, 1803, 768, 783, 796]
private theorem ok46 : cycleOK c46 = true := by decide
private theorem cover46 : c46.toFinset ⊆ c44.toFinset ∪ c45.toFinset := by decide
private def c47 : List Nat := [271, 286, 301, 316, 1320, 1305, 450, 465, 630, 658, 853, 838, 822, 796, 541, 526]
private theorem ok47 : cycleOK c47 = true := by decide
private def c48 : List Nat := [450, 465, 630, 658, 853, 838, 822, 796, 783, 768, 1803, 1793, 1781, 1371, 1356, 1341, 1320, 1305]
private theorem ok48 : cycleOK c48 = true := by decide
private theorem cover48 : c48.toFinset ⊆ c45.toFinset ∪ c47.toFinset := by decide
private def c49 : List Nat := [450, 465, 630, 658, 853, 838, 822, 796, 541, 556, 966, 951, 936, 915, 1110, 1095, 1082, 1341, 1320, 1305]
private theorem ok49 : cycleOK c49 = true := by decide
private theorem cover49 : c49.toFinset ⊆ c46.toFinset ∪ c48.toFinset := by decide
private def c50 : List Nat := [193, 203, 218, 1793, 1781, 1371, 1356, 1341, 1320, 1305, 1290, 976, 991, 1006, 1033, 1048]
private theorem ok50 : cycleOK c50 = true := by decide
private def c51 : List Nat := [176, 193, 1048, 1033, 1006, 991, 976, 1290, 1305, 1320, 1341, 1082, 1095, 1510, 1522, 1535, 496, 492]
private theorem ok51 : cycleOK c51 = true := by decide
private theorem cover51 : c51.toFinset ⊆ c50.toFinset ∪ c30.toFinset := by decide
private def c52 : List Nat := [176, 193, 1048, 1033, 1006, 991, 976, 965, 950, 1745, 1730, 1715, 1550, 1535, 496, 492]
private theorem ok52 : cycleOK c52 = true := by decide
private def c53 : List Nat := [1, 256, 271, 526, 511, 496, 492, 176, 193, 1048, 1033, 1006, 991, 1846, 1861, 1876]
private theorem ok53 : cycleOK c53 = true := by decide
private def c54 : List Nat := [1, 256, 271, 526, 511, 496, 1535, 1550, 1715, 1730, 1745, 950, 965, 976, 991, 1846, 1861, 1876]
private theorem ok54 : cycleOK c54 = true := by decide
private theorem cover54 : c54.toFinset ⊆ c52.toFinset ∪ c53.toFinset := by decide
private def c55 : List Nat := [1, 256, 271, 526, 511, 496, 1535, 1522, 1510, 1095, 1082, 1341, 1320, 1305, 1290, 976, 991, 1846, 1861, 1876]
private theorem ok55 : cycleOK c55 = true := by decide
private theorem cover55 : c55.toFinset ⊆ c51.toFinset ∪ c54.toFinset := by decide
private def c56 : List Nat := [1, 256, 271, 526, 541, 556, 966, 951, 936, 915, 1110, 1095, 1082, 1341, 1320, 1305, 1290, 976, 991, 1846, 1861, 1876]
private theorem ok56 : cycleOK c56 = true := by decide
private theorem cover56 : c56.toFinset ⊆ c49.toFinset ∪ c55.toFinset := by decide
private def c57 : List Nat := [271, 286, 691, 706, 731, 746, 911, 886, 1420, 1397, 1389, 1371, 1356, 1341, 1082, 1095, 1110, 915, 936, 951, 966, 556, 541, 526]
private theorem ok57 : cycleOK c57 = true := by decide
private theorem cover57 : c57.toFinset ⊆ c43.toFinset ∪ c56.toFinset := by decide
private def c58 : List Nat := [271, 286, 691, 706, 1027, 1042, 1057, 1072, 817, 806, 793, 778, 1813, 1822, 1837, 1522, 1510, 1095, 1110, 915, 936, 951, 966, 556, 541, 526]
private theorem ok58 : cycleOK c58 = true := by decide
private theorem cover58 : c58.toFinset ⊆ c29.toFinset ∪ c57.toFinset := by decide
private def c59 : List Nat := [959, 974, 985, 1000, 1855, 1840, 1525, 1513, 1098, 1085, 1344, 1359, 1374, 1784, 1769, 1754]
private theorem ok59 : cycleOK c59 = true := by decide
private def c60 : List Nat := [959, 974, 985, 1299, 1279, 1264, 1249, 1565, 1584, 1599, 1614, 1359, 1374, 1784, 1769, 1754]
private theorem ok60 : cycleOK c60 = true := by decide
private def c61 : List Nat := [985, 1000, 1855, 1840, 1525, 1513, 1098, 1085, 1344, 1359, 1614, 1599, 1584, 1565, 1249, 1264, 1279, 1299]
private theorem ok61 : cycleOK c61 = true := by decide
private theorem cover61 : c61.toFinset ⊆ c59.toFinset ∪ c60.toFinset := by decide
private def c62 : List Nat := [375, 390, 405, 1200, 1185, 1170, 1164, 1685, 1700, 1715, 1550, 1565, 1584, 1599, 594, 570]
private theorem ok62 : cycleOK c62 = true := by decide
private def c63 : List Nat := [52, 67, 82, 607, 594, 570, 375, 390, 405, 1200, 1185, 1170, 1015, 1027, 1042, 1057]
private theorem ok63 : cycleOK c63 = true := by decide
private def c64 : List Nat := [52, 67, 82, 607, 594, 1599, 1584, 1565, 1550, 1715, 1700, 1685, 1164, 1170, 1015, 1027, 1042, 1057]
private theorem ok64 : cycleOK c64 = true := by decide
private theorem cover64 : c64.toFinset ⊆ c62.toFinset ∪ c63.toFinset := by decide
private def c65 : List Nat := [52, 67, 82, 607, 594, 1599, 1614, 1359, 1344, 1085, 1098, 1513, 1525, 1840, 1855, 1000, 1015, 1027, 1042, 1057]
private theorem ok65 : cycleOK c65 = true := by decide
private theorem cover65 : c65.toFinset ⊆ c61.toFinset ∪ c64.toFinset := by decide
private def c66 : List Nat := [9, 24, 429, 444, 459, 1314, 1299, 1279, 1264, 1249, 1565, 1584, 1599, 1614, 1629, 1884]
private theorem ok66 : cycleOK c66 = true := by decide
private def c67 : List Nat := [9, 24, 429, 444, 459, 1314, 1299, 985, 974, 959, 1754, 1769, 1784, 1374, 1359, 1614, 1629, 1884]
private theorem ok67 : cycleOK c67 = true := by decide
private theorem cover67 : c67.toFinset ⊆ c60.toFinset ∪ c66.toFinset := by decide
private def c68 : List Nat := [9, 24, 429, 444, 459, 1314, 1299, 985, 1000, 1855, 1840, 1525, 1513, 1098, 1085, 1344, 1359, 1614, 1629, 1884]
private theorem ok68 : cycleOK c68 = true := by decide
private theorem cover68 : c68.toFinset ⊆ c61.toFinset ∪ c67.toFinset := by decide
private def c69 : List Nat := [9, 24, 429, 444, 459, 1314, 1299, 985, 1000, 1015, 1027, 1042, 1057, 52, 67, 82, 607, 594, 1599, 1614, 1629, 1884]
private theorem ok69 : cycleOK c69 = true := by decide
private theorem cover69 : c69.toFinset ⊆ c65.toFinset ∪ c68.toFinset := by decide
private def c70 : List Nat := [9, 24, 39, 54, 69, 84, 99, 1816, 1831, 1516, 1504, 1104, 1119, 1134, 249, 264]
private theorem ok70 : cycleOK c70 = true := by decide
private def c71 : List Nat := [9, 24, 39, 54, 69, 84, 609, 596, 572, 377, 362, 204, 219, 234, 249, 264]
private theorem ok71 : cycleOK c71 = true := by decide
private def c72 : List Nat := [84, 99, 1816, 1831, 1516, 1504, 1104, 1119, 1134, 249, 234, 219, 204, 362, 377, 572, 596, 609]
private theorem ok72 : cycleOK c72 = true := by decide
private theorem cover72 : c72.toFinset ⊆ c70.toFinset ∪ c71.toFinset := by decide
private def c73 : List Nat := [9, 24, 39, 54, 69, 84, 609, 616, 640, 653, 665, 684, 699, 294, 279, 264]
private theorem ok73 : cycleOK c73 = true := by decide
private def c74 : List Nat := [204, 219, 234, 249, 264, 279, 294, 699, 684, 665, 653, 640, 616, 609, 596, 572, 377, 362]
private theorem ok74 : cycleOK c74 = true := by decide
private theorem cover74 : c74.toFinset ⊆ c73.toFinset ∪ c71.toFinset := by decide
private def c75 : List Nat := [84, 99, 1816, 1831, 1516, 1504, 1104, 1119, 1134, 249, 264, 279, 294, 699, 684, 665, 653, 640, 616, 609]
private theorem ok75 : cycleOK c75 = true := by decide
private theorem cover75 : c75.toFinset ⊆ c72.toFinset ∪ c74.toFinset := by decide
private def c76 : List Nat := [950, 965, 976, 991, 1846, 1831, 1516, 1504, 1104, 1091, 1335, 1350, 1365, 1775, 1760, 1745]
private theorem ok76 : cycleOK c76 = true := by decide
private def c77 : List Nat := [170, 187, 197, 212, 1787, 1775, 1365, 1350, 1335, 1091, 1104, 1504, 1516, 1544, 505, 486]
private theorem ok77 : cycleOK c77 = true := by decide
private def c78 : List Nat := [170, 187, 197, 212, 1787, 1775, 1760, 1745, 950, 965, 976, 991, 1846, 1831, 1516, 1544, 505, 486]
private theorem ok78 : cycleOK c78 = true := by decide
private theorem cover78 : c78.toFinset ⊆ c76.toFinset ∪ c77.toFinset := by decide
private def c79 : List Nat := [84, 99, 1816, 1831, 1846, 991, 976, 965, 950, 1745, 1760, 665, 653, 640, 616, 609]
private theorem ok79 : cycleOK c79 = true := by decide
private def c80 : List Nat := [84, 99, 1816, 1831, 1516, 1504, 1104, 1091, 1335, 1350, 1365, 1775, 1760, 665, 653, 640, 616, 609]
private theorem ok80 : cycleOK c80 = true := by decide
private theorem cover80 : c80.toFinset ⊆ c76.toFinset ∪ c79.toFinset := by decide
private def c81 : List Nat := [84, 99, 1816, 1831, 1516, 1544, 505, 486, 170, 187, 197, 212, 1787, 1775, 1760, 665, 653, 640, 616, 609]
private theorem ok81 : cycleOK c81 = true := by decide
private theorem cover81 : c81.toFinset ⊆ c78.toFinset ∪ c80.toFinset := by decide
private def c82 : List Nat := [170, 187, 197, 212, 1787, 1775, 1760, 665, 684, 699, 294, 279, 264, 249, 1134, 1119, 1104, 1504, 1516, 1544, 505, 486]
private theorem ok82 : cycleOK c82 = true := by decide
private theorem cover82 : c82.toFinset ⊆ c75.toFinset ∪ c81.toFinset := by decide
private def c83 : List Nat := [9, 24, 429, 444, 459, 1314, 1299, 985, 1000, 1015, 1027, 1042, 187, 197, 212, 1787, 1775, 1760, 665, 684, 699, 294, 279, 264]
private theorem ok83 : cycleOK c83 = true := by decide
private theorem cover83 : c83.toFinset ⊆ c69.toFinset ∪ c82.toFinset := by decide
private def c84 : List Nat := [665, 684, 1471, 1486, 1501, 1528, 1541, 1556, 1571, 1575, 1590, 1605, 1350, 1365, 1775, 1760]
private theorem ok84 : cycleOK c84 = true := by decide
private def c85 : List Nat := [197, 212, 1787, 1775, 1365, 1350, 1605, 1590, 1575, 1571, 1556, 1721, 1706, 341, 357, 370]
private theorem ok85 : cycleOK c85 = true := by decide
private def c86 : List Nat := [197, 212, 1787, 1775, 1760, 665, 684, 1471, 1486, 1501, 1528, 1541, 1556, 1721, 1706, 341, 357, 370]
private theorem ok86 : cycleOK c86 = true := by decide
private theorem cover86 : c86.toFinset ⊆ c84.toFinset ∪ c85.toFinset := by decide
private def c87 : List Nat := [110, 122, 148, 935, 950, 965, 976, 991, 1006, 1176, 1155, 1691, 1706, 341, 320, 305]
private theorem ok87 : cycleOK c87 = true := by decide
private def c88 : List Nat := [110, 122, 148, 935, 950, 1745, 1760, 1775, 1787, 212, 197, 370, 357, 341, 320, 305]
private theorem ok88 : cycleOK c88 = true := by decide
private def c89 : List Nat := [197, 212, 1787, 1775, 1760, 1745, 950, 965, 976, 991, 1006, 1176, 1155, 1691, 1706, 341, 357, 370]
private theorem ok89 : cycleOK c89 = true := by decide
private theorem cover89 : c89.toFinset ⊆ c87.toFinset ∪ c88.toFinset := by decide
private def c90 : List Nat := [665, 684, 1471, 1486, 1501, 1528, 1541, 1556, 1721, 1706, 1691, 1155, 1176, 1006, 991, 976, 965, 950, 1745, 1760]
private theorem ok90 : cycleOK c90 = true := by decide
private theorem cover90 : c90.toFinset ⊆ c86.toFinset ∪ c89.toFinset := by decide
private def c91 : List Nat := [0, 255, 240, 1125, 1140, 1155, 1691, 1706, 1721, 1556, 1571, 1575, 1590, 1605, 1620, 1875]
private theorem ok91 : cycleOK c91 = true := by decide
private def c92 : List Nat := [0, 255, 240, 1125, 1140, 615, 639, 474, 459, 1314, 1329, 1335, 1350, 1605, 1620, 1875]
private theorem ok92 : cycleOK c92 = true := by decide
private def c93 : List Nat := [459, 474, 639, 615, 1140, 1155, 1691, 1706, 1721, 1556, 1571, 1575, 1590, 1605, 1350, 1335, 1329, 1314]
private theorem ok93 : cycleOK c93 = true := by decide
private theorem cover93 : c93.toFinset ⊆ c91.toFinset ∪ c92.toFinset := by decide
private def c94 : List Nat := [96, 115, 310, 325, 1329, 1335, 1350, 1605, 1590, 1575, 1571, 1556, 1541, 1528, 1843, 1828]
private theorem ok94 : cycleOK c94 = true := by decide
private def c95 : List Nat := [96, 115, 310, 325, 1329, 1314, 1299, 1279, 1450, 1458, 1471, 1486, 1501, 1528, 1843, 1828]
private theorem ok95 : cycleOK c95 = true := by decide
private def c96 : List Nat := [1279, 1299, 1314, 1329, 1335, 1350, 1605, 1590, 1575, 1571, 1556, 1541, 1528, 1501, 1486, 1471, 1458, 1450]
private theorem ok96 : cycleOK c96 = true := by decide
private theorem cover96 : c96.toFinset ⊆ c94.toFinset ∪ c95.toFinset := by decide
private def c97 : List Nat := [459, 474, 639, 615, 1140, 1155, 1691, 1706, 1721, 1556, 1541, 1528, 1501, 1486, 1471, 1458, 1450, 1279, 1299, 1314]
private theorem ok97 : cycleOK c97 = true := by decide
private theorem cover97 : c97.toFinset ⊆ c93.toFinset ∪ c96.toFinset := by decide
private def c98 : List Nat := [459, 474, 639, 615, 1140, 1155, 1176, 1006, 991, 976, 965, 950, 1745, 1760, 665, 684, 1471, 1458, 1450, 1279, 1299, 1314]
private theorem ok98 : cycleOK c98 = true := by decide
private theorem cover98 : c98.toFinset ⊆ c90.toFinset ∪ c97.toFinset := by decide
private def c99 : List Nat := [210, 225, 240, 1125, 1140, 1155, 1176, 1006, 1033, 712, 697, 682, 663, 1758, 1773, 1785]
private theorem ok99 : cycleOK c99 = true := by decide
private def c100 : List Nat := [68, 83, 608, 615, 1140, 1155, 1176, 1006, 1033, 712, 697, 682, 1484, 1456, 1448, 1433]
private theorem ok100 : cycleOK c100 = true := by decide
private def c101 : List Nat := [68, 83, 608, 615, 1140, 1125, 240, 225, 210, 1785, 1773, 1758, 663, 682, 1484, 1456, 1448, 1433]
private theorem ok101 : cycleOK c101 = true := by decide
private theorem cover101 : c101.toFinset ⊆ c99.toFinset ∪ c100.toFinset := by decide
private def c102 : List Nat := [270, 285, 300, 315, 336, 1701, 1686, 1666, 1651, 1456, 1448, 1433, 1418, 1395, 510, 525]
private theorem ok102 : cycleOK c102 = true := by decide
private def c103 : List Nat := [0, 15, 420, 435, 750, 765, 780, 1666, 1686, 1701, 336, 315, 300, 285, 270, 255]
private theorem ok103 : cycleOK c103 = true := by decide
private def c104 : List Nat := [0, 15, 420, 435, 750, 765, 780, 1666, 1651, 1456, 1448, 1433, 1418, 1395, 510, 525, 270, 255]
private theorem ok104 : cycleOK c104 = true := by decide
private theorem cover104 : c104.toFinset ⊆ c102.toFinset ∪ c103.toFinset := by decide
private def c105 : List Nat := [0, 15, 420, 435, 750, 765, 780, 1666, 1651, 1456, 1448, 1433, 68, 83, 608, 615, 1140, 1125, 240, 255]
private theorem ok105 : cycleOK c105 = true := by decide
private theorem cover105 : c105.toFinset ⊆ c101.toFinset ∪ c104.toFinset := by decide
private def c106 : List Nat := [212, 227, 1262, 1277, 1448, 1433, 1418, 1395, 510, 495, 1534, 1521, 1836, 1821, 1812, 1787]
private theorem ok106 : cycleOK c106 = true := by decide
private def c107 : List Nat := [495, 510, 525, 540, 555, 965, 950, 1745, 1760, 1775, 1787, 1812, 1821, 1836, 1521, 1534]
private theorem ok107 : cycleOK c107 = true := by decide
private def c108 : List Nat := [212, 227, 1262, 1277, 1448, 1433, 1418, 1395, 510, 525, 540, 555, 965, 950, 1745, 1760, 1775, 1787]
private theorem ok108 : cycleOK c108 = true := by decide
private theorem cover108 : c108.toFinset ⊆ c106.toFinset ∪ c107.toFinset := by decide
private def c109 : List Nat := [0, 255, 270, 525, 540, 555, 965, 950, 1745, 1760, 1775, 1365, 1350, 1605, 1620, 1875]
private theorem ok109 : cycleOK c109 = true := by decide
private def c110 : List Nat := [0, 255, 270, 525, 510, 495, 1534, 1521, 1836, 1821, 1812, 1787, 1775, 1365, 1350, 1605, 1620, 1875]
private theorem ok110 : cycleOK c110 = true := by decide
private theorem cover110 : c110.toFinset ⊆ c107.toFinset ∪ c109.toFinset := by decide
private def c111 : List Nat := [0, 255, 270, 525, 510, 1395, 1418, 1433, 1448, 1277, 1262, 227, 212, 1787, 1775, 1365, 1350, 1605, 1620, 1875]
private theorem ok111 : cycleOK c111 = true := by decide
private theorem cover111 : c111.toFinset ⊆ c108.toFinset ∪ c110.toFinset := by decide
private def c112 : List Nat := [0, 255, 240, 1125, 1140, 615, 608, 83, 68, 1433, 1448, 1277, 1262, 227, 212, 1787, 1775, 1365, 1350, 1605, 1620, 1875]
private theorem ok112 : cycleOK c112 = true := by decide
private theorem cover112 : c112.toFinset ⊆ c105.toFinset ∪ c111.toFinset := by decide
private def c113 : List Nat := [0, 255, 240, 1125, 1140, 615, 639, 474, 459, 1314, 1299, 1279, 1450, 1458, 1471, 684, 665, 1760, 1775, 1365, 1350, 1605, 1620, 1875]
private theorem ok113 : cycleOK c113 = true := by decide
private theorem cover113 : c113.toFinset ⊆ c98.toFinset ∪ c112.toFinset := by decide
private def c114 : List Nat := [0, 255, 240, 1125, 1140, 615, 639, 474, 459, 1314, 1299, 985, 1000, 1015, 1027, 1042, 187, 197, 212, 1787, 1775, 1365, 1350, 1605, 1620, 1875]
private theorem ok114 : cycleOK c114 = true := by decide
private theorem cover114 : c114.toFinset ⊆ c83.toFinset ∪ c113.toFinset := by decide
private def c115 : List Nat := [0, 255, 240, 1125, 1110, 1095, 1510, 1522, 1837, 1822, 1813, 778, 793, 806, 817, 1072, 1057, 1042, 187, 197, 212, 1787, 1775, 1365, 1350, 1605, 1620, 1875]
private theorem ok115 : cycleOK c115 = true := by decide
private theorem cover115 : c115.toFinset ⊆ c58.toFinset ∪ c114.toFinset := by decide
private def c116 : List Nat := [146, 161, 176, 492, 496, 511, 526, 271, 286, 691, 706, 731, 746, 911, 927, 933]
private theorem ok116 : cycleOK c116 = true := by decide
private def c117 : List Nat := [120, 146, 161, 176, 492, 496, 511, 526, 271, 256, 241, 226, 1261, 1246, 1230, 1215]
private theorem ok117 : cycleOK c117 = true := by decide
private def c118 : List Nat := [120, 146, 933, 927, 911, 746, 731, 706, 691, 286, 271, 256, 241, 226, 1261, 1246, 1230, 1215]
private theorem ok118 : cycleOK c118 = true := by decide
private theorem cover118 : c118.toFinset ⊆ c116.toFinset ∪ c117.toFinset := by decide
private def c119 : List Nat := [241, 256, 271, 286, 301, 316, 1320, 1305, 450, 435, 750, 735, 900, 916, 1111, 1126]
private theorem ok119 : cycleOK c119 = true := by decide
private def c120 : List Nat := [226, 241, 1126, 1111, 916, 900, 735, 750, 435, 420, 405, 1200, 1215, 1230, 1246, 1261]
private theorem ok120 : cycleOK c120 = true := by decide
private def c121 : List Nat := [226, 241, 256, 271, 286, 301, 316, 1320, 1305, 450, 435, 420, 405, 1200, 1215, 1230, 1246, 1261]
private theorem ok121 : cycleOK c121 = true := by decide
private theorem cover121 : c121.toFinset ⊆ c119.toFinset ∪ c120.toFinset := by decide
private def c122 : List Nat := [120, 146, 933, 927, 911, 746, 731, 706, 691, 286, 301, 316, 1320, 1305, 450, 435, 420, 405, 1200, 1215]
private theorem ok122 : cycleOK c122 = true := by decide
private theorem cover122 : c122.toFinset ⊆ c118.toFinset ∪ c121.toFinset := by decide
private def c123 : List Nat := [146, 161, 176, 492, 496, 1535, 1522, 1510, 1095, 1082, 1341, 1320, 316, 301, 286, 691, 706, 731, 746, 911, 927, 933]
private theorem ok123 : cycleOK c123 = true := by decide
private theorem cover123 : c123.toFinset ⊆ c35.toFinset ∪ c122.toFinset := by decide
private def c124 : List Nat := [674, 678, 1480, 1495, 1510, 1522, 1535, 1550, 1565, 1584, 1599, 1614, 1359, 1374, 1784, 1769]
private theorem ok124 : cycleOK c124 = true := by decide
private def c125 : List Nat := [674, 678, 1480, 1495, 1510, 1522, 1535, 1550, 1565, 1249, 1264, 1279, 1299, 985, 974, 959, 1754, 1769]
private theorem ok125 : cycleOK c125 = true := by decide
private theorem cover125 : c125.toFinset ⊆ c124.toFinset ∪ c60.toFinset := by decide
private def c126 : List Nat := [357, 370, 385, 400, 1495, 1480, 678, 674, 1769, 1754, 959, 944, 923, 907, 897, 882]
private theorem ok126 : cycleOK c126 = true := by decide
private def c127 : List Nat := [187, 197, 370, 357, 882, 897, 907, 923, 944, 959, 974, 985, 1000, 1015, 1027, 1042]
private theorem ok127 : cycleOK c127 = true := by decide
private def c128 : List Nat := [187, 197, 370, 385, 400, 1495, 1480, 678, 674, 1769, 1754, 959, 974, 985, 1000, 1015, 1027, 1042]
private theorem ok128 : cycleOK c128 = true := by decide
private theorem cover128 : c128.toFinset ⊆ c126.toFinset ∪ c127.toFinset := by decide
private def c129 : List Nat := [187, 197, 370, 385, 400, 1495, 1510, 1522, 1535, 1550, 1565, 1249, 1264, 1279, 1299, 985, 1000, 1015, 1027, 1042]
private theorem ok129 : cycleOK c129 = true := by decide
private theorem cover129 : c129.toFinset ⊆ c125.toFinset ∪ c128.toFinset := by decide
private def c130 : List Nat := [214, 229, 1264, 1249, 1565, 1550, 1535, 496, 492, 477, 642, 655, 667, 1762, 1777, 1789]
private theorem ok130 : cycleOK c130 = true := by decide
private def c131 : List Nat := [477, 492, 496, 1535, 1550, 1565, 1249, 1264, 1279, 1299, 985, 1000, 1855, 1870, 865, 850, 655, 642]
private theorem ok131 : cycleOK c131 = true := by decide
private theorem cover131 : c131.toFinset ⊆ c0.toFinset ∪ c130.toFinset := by decide
private def c132 : List Nat := [108, 120, 146, 161, 176, 492, 477, 642, 655, 850, 865, 880, 355, 339, 318, 303]
private theorem ok132 : cycleOK c132 = true := by decide
private def c133 : List Nat := [108, 120, 1215, 1200, 1185, 1170, 1015, 1000, 1855, 1870, 865, 880, 355, 339, 318, 303]
private theorem ok133 : cycleOK c133 = true := by decide
private def c134 : List Nat := [120, 146, 161, 176, 492, 477, 642, 655, 850, 865, 1870, 1855, 1000, 1015, 1170, 1185, 1200, 1215]
private theorem ok134 : cycleOK c134 = true := by decide
private theorem cover134 : c134.toFinset ⊆ c132.toFinset ∪ c133.toFinset := by decide
private def c135 : List Nat := [120, 146, 161, 176, 492, 496, 1535, 1550, 1565, 1249, 1264, 1279, 1299, 985, 1000, 1015, 1170, 1185, 1200, 1215]
private theorem ok135 : cycleOK c135 = true := by decide
private theorem cover135 : c135.toFinset ⊆ c131.toFinset ∪ c134.toFinset := by decide
private def c136 : List Nat := [120, 146, 161, 176, 492, 496, 1535, 1522, 1510, 1495, 400, 385, 370, 197, 187, 1042, 1027, 1015, 1170, 1185, 1200, 1215]
private theorem ok136 : cycleOK c136 = true := by decide
private theorem cover136 : c136.toFinset ⊆ c129.toFinset ∪ c135.toFinset := by decide
private def c137 : List Nat := [120, 146, 161, 176, 492, 496, 1535, 1522, 1510, 1095, 1082, 1341, 1320, 316, 301, 286, 691, 706, 1027, 1015, 1170, 1185, 1200, 1215]
private theorem ok137 : cycleOK c137 = true := by decide
private theorem cover137 : c137.toFinset ⊆ c123.toFinset ∪ c136.toFinset := by decide
private def c138 : List Nat := [197, 212, 1787, 1775, 1760, 1745, 1730, 1715, 1550, 1535, 1522, 1510, 1495, 400, 385, 370]
private theorem ok138 : cycleOK c138 = true := by decide
private def c139 : List Nat := [357, 370, 385, 400, 1495, 1510, 1522, 1535, 1550, 1565, 1584, 727, 742, 907, 897, 882]
private theorem ok139 : cycleOK c139 = true := by decide
private def c140 : List Nat := [197, 212, 1787, 1775, 1760, 1745, 1730, 1715, 1550, 1565, 1584, 727, 742, 907, 897, 882, 357, 370]
private theorem ok140 : cycleOK c140 = true := by decide
private theorem cover140 : c140.toFinset ⊆ c138.toFinset ∪ c139.toFinset := by decide
private def c141 : List Nat := [187, 197, 212, 1787, 1775, 1760, 1745, 1730, 1715, 1700, 1685, 1164, 1170, 1015, 1027, 1042]
private theorem ok141 : cycleOK c141 = true := by decide
private def c142 : List Nat := [187, 197, 370, 385, 400, 1495, 1510, 1522, 1535, 1550, 1715, 1700, 1685, 1164, 1170, 1015, 1027, 1042]
private theorem ok142 : cycleOK c142 = true := by decide
private theorem cover142 : c142.toFinset ⊆ c138.toFinset ∪ c141.toFinset := by decide
private def c143 : List Nat := [187, 197, 370, 357, 882, 897, 907, 742, 727, 1584, 1565, 1550, 1715, 1700, 1685, 1164, 1170, 1015, 1027, 1042]
private theorem ok143 : cycleOK c143 = true := by decide
private theorem cover143 : c143.toFinset ⊆ c140.toFinset ∪ c142.toFinset := by decide
private def c144 : List Nat := [52, 67, 82, 607, 594, 1599, 1584, 1565, 1550, 1535, 496, 511, 526, 271, 286, 691, 706, 1027, 1042, 1057]
private theorem ok144 : cycleOK c144 = true := by decide
private theorem cover144 : c144.toFinset ⊆ c41.toFinset ∪ c64.toFinset := by decide
private def c145 : List Nat := [187, 197, 370, 357, 882, 897, 907, 742, 727, 1584, 1565, 1550, 1535, 496, 511, 526, 271, 286, 691, 706, 1027, 1042]
private theorem ok145 : cycleOK c145 = true := by decide
private theorem cover145 : c145.toFinset ⊆ c143.toFinset ∪ c144.toFinset := by decide
private def c146 : List Nat := [187, 197, 370, 357, 882, 897, 907, 742, 727, 1584, 1565, 1550, 1535, 1522, 1837, 1822, 1813, 778, 793, 806, 817, 1072, 1057, 1042]
private theorem ok146 : cycleOK c146 = true := by decide
private theorem cover146 : c146.toFinset ⊆ c145.toFinset ∪ c14.toFinset := by decide
private def c147 : List Nat := [187, 197, 370, 357, 882, 897, 907, 742, 727, 1584, 1565, 1550, 1535, 1522, 1510, 1095, 1082, 1341, 1320, 316, 301, 286, 691, 706, 1027, 1042]
private theorem ok147 : cycleOK c147 = true := by decide
private theorem cover147 : c147.toFinset ⊆ c137.toFinset ∪ c146.toFinset := by decide
private def c148 : List Nat := [6, 261, 246, 1131, 1146, 1161, 1682, 1697, 1712, 1547, 1562, 1581, 1596, 1611, 1626, 1881]
private theorem ok148 : cycleOK c148 = true := by decide
private def c149 : List Nat := [6, 261, 246, 1131, 1146, 621, 630, 465, 450, 1305, 1320, 1341, 1356, 1611, 1626, 1881]
private theorem ok149 : cycleOK c149 = true := by decide
private def c150 : List Nat := [450, 465, 630, 621, 1146, 1161, 1682, 1697, 1712, 1547, 1562, 1581, 1596, 1611, 1356, 1341, 1320, 1305]
private theorem ok150 : cycleOK c150 = true := by decide
private theorem cover150 : c150.toFinset ⊆ c148.toFinset ∪ c149.toFinset := by decide
private def c151 : List Nat := [120, 146, 933, 948, 963, 568, 553, 538, 523, 508, 1532, 1547, 1562, 1246, 1230, 1215]
private theorem ok151 : cycleOK c151 = true := by decide
private def c152 : List Nat := [120, 146, 933, 948, 963, 568, 553, 808, 780, 765, 750, 435, 420, 405, 1200, 1215]
private theorem ok152 : cycleOK c152 = true := by decide
private def c153 : List Nat := [405, 420, 435, 750, 765, 780, 808, 553, 538, 523, 508, 1532, 1547, 1562, 1246, 1230, 1215, 1200]
private theorem ok153 : cycleOK c153 = true := by decide
private theorem cover153 : c153.toFinset ⊆ c151.toFinset ∪ c152.toFinset := by decide
private def c154 : List Nat := [435, 450, 1305, 1320, 1341, 1356, 1611, 1596, 1581, 1562, 1547, 1532, 508, 523, 538, 553, 808, 780, 765, 750]
private theorem ok154 : cycleOK c154 = true := by decide
private theorem cover154 : c154.toFinset ⊆ c150.toFinset ∪ c153.toFinset := by decide
private def c155 : List Nat := [0, 15, 420, 435, 450, 1305, 1290, 1285, 1441, 1464, 1477, 675, 690, 285, 270, 255]
private theorem ok155 : cycleOK c155 = true := by decide
private def c156 : List Nat := [0, 15, 420, 435, 450, 1305, 1290, 976, 991, 1006, 1176, 1155, 1140, 1125, 240, 255]
private theorem ok156 : cycleOK c156 = true := by decide
private def c157 : List Nat := [240, 255, 270, 285, 690, 675, 1477, 1464, 1441, 1285, 1290, 976, 991, 1006, 1176, 1155, 1140, 1125]
private theorem ok157 : cycleOK c157 = true := by decide
private theorem cover157 : c157.toFinset ⊆ c155.toFinset ∪ c156.toFinset := by decide
private def c158 : List Nat := [210, 225, 240, 255, 270, 285, 690, 675, 1477, 1492, 1507, 1519, 1834, 1819, 1810, 1785]
private theorem ok158 : cycleOK c158 = true := by decide
private def c159 : List Nat := [210, 225, 240, 1125, 1140, 615, 639, 474, 489, 508, 1532, 1519, 1834, 1819, 1810, 1785]
private theorem ok159 : cycleOK c159 = true := by decide
private def c160 : List Nat := [240, 255, 270, 285, 690, 675, 1477, 1492, 1507, 1519, 1532, 508, 489, 474, 639, 615, 1140, 1125]
private theorem ok160 : cycleOK c160 = true := by decide
private theorem cover160 : c160.toFinset ⊆ c158.toFinset ∪ c159.toFinset := by decide
private def c161 : List Nat := [474, 489, 508, 1532, 1519, 1507, 1492, 1477, 1464, 1441, 1285, 1290, 976, 991, 1006, 1176, 1155, 1140, 615, 639]
private theorem ok161 : cycleOK c161 = true := by decide
private theorem cover161 : c161.toFinset ⊆ c157.toFinset ∪ c160.toFinset := by decide
private def c162 : List Nat := [474, 489, 508, 1532, 1547, 1562, 1581, 1596, 1611, 1356, 1341, 1320, 1305, 1290, 976, 991, 1006, 1176, 1155, 1140, 615, 639]
private theorem ok162 : cycleOK c162 = true := by decide
private theorem cover162 : c162.toFinset ⊆ c154.toFinset ∪ c161.toFinset := by decide
private def c163 : List Nat := [130, 141, 156, 1641, 1656, 1671, 1691, 1155, 1140, 615, 639, 652, 847, 832, 1240, 1225]
private theorem ok163 : cycleOK c163 = true := by decide
private def c164 : List Nat := [99, 118, 130, 141, 156, 1641, 1656, 1671, 1691, 1155, 1176, 1006, 991, 1846, 1831, 1816]
private theorem ok164 : cycleOK c164 = true := by decide
private def c165 : List Nat := [99, 118, 130, 1225, 1240, 832, 847, 652, 639, 615, 1140, 1155, 1176, 1006, 991, 1846, 1831, 1816]
private theorem ok165 : cycleOK c165 = true := by decide
private theorem cover165 : c165.toFinset ⊆ c163.toFinset ∪ c164.toFinset := by decide
private def c166 : List Nat := [99, 118, 313, 328, 1332, 1338, 1353, 1368, 1386, 1191, 1176, 1006, 991, 1846, 1831, 1816]
private theorem ok166 : cycleOK c166 = true := by decide
private def c167 : List Nat := [118, 130, 141, 156, 1641, 1656, 1671, 1691, 1155, 1176, 1191, 1386, 1368, 1353, 1338, 1332, 328, 313]
private theorem ok167 : cycleOK c167 = true := by decide
private theorem cover167 : c167.toFinset ⊆ c164.toFinset ∪ c166.toFinset := by decide
private def c168 : List Nat := [118, 130, 1225, 1240, 832, 847, 652, 639, 615, 1140, 1155, 1176, 1191, 1386, 1368, 1353, 1338, 1332, 328, 313]
private theorem ok168 : cycleOK c168 = true := by decide
private theorem cover168 : c168.toFinset ⊆ c165.toFinset ∪ c167.toFinset := by decide
private def c169 : List Nat := [668, 687, 1474, 1461, 1656, 1671, 785, 798, 824, 1079, 1094, 1338, 1353, 1368, 1778, 1763]
private theorem ok169 : cycleOK c169 = true := by decide
private def c170 : List Nat := [118, 130, 141, 156, 1641, 1656, 1671, 785, 798, 824, 1079, 1094, 1338, 1332, 328, 313]
private theorem ok170 : cycleOK c170 = true := by decide
private def c171 : List Nat := [118, 130, 141, 156, 1641, 1656, 1461, 1474, 687, 668, 1763, 1778, 1368, 1353, 1338, 1332, 328, 313]
private theorem ok171 : cycleOK c171 = true := by decide
private theorem cover171 : c171.toFinset ⊆ c169.toFinset ∪ c170.toFinset := by decide
private def c172 : List Nat := [668, 687, 1474, 1461, 1453, 1282, 1267, 1252, 1236, 1221, 1206, 1191, 1386, 1368, 1778, 1763]
private theorem ok172 : cycleOK c172 = true := by decide
private def c173 : List Nat := [6, 21, 426, 411, 1206, 1221, 1236, 1252, 1267, 1282, 1453, 1461, 1656, 1641, 1626, 1881]
private theorem ok173 : cycleOK c173 = true := by decide
private def c174 : List Nat := [6, 21, 426, 411, 1206, 1191, 1386, 1368, 1778, 1763, 668, 687, 1474, 1461, 1656, 1641, 1626, 1881]
private theorem ok174 : cycleOK c174 = true := by decide
private theorem cover174 : c174.toFinset ⊆ c172.toFinset ∪ c173.toFinset := by decide
private def c175 : List Nat := [6, 21, 426, 411, 1206, 1191, 1386, 1368, 1353, 1338, 1332, 328, 313, 118, 130, 141, 156, 1641, 1626, 1881]
private theorem ok175 : cycleOK c175 = true := by decide
private theorem cover175 : c175.toFinset ⊆ c171.toFinset ∪ c174.toFinset := by decide
private def c176 : List Nat := [6, 21, 426, 411, 1206, 1191, 1176, 1155, 1140, 615, 639, 652, 847, 832, 1240, 1225, 130, 141, 156, 1641, 1626, 1881]
private theorem ok176 : cycleOK c176 = true := by decide
private theorem cover176 : c176.toFinset ⊆ c168.toFinset ∪ c175.toFinset := by decide
private def c177 : List Nat := [130, 141, 156, 1641, 1626, 1611, 1356, 1341, 1320, 1305, 1290, 976, 991, 1006, 1176, 1155, 1140, 615, 639, 652, 847, 832, 1240, 1225]
private theorem ok177 : cycleOK c177 = true := by decide
private theorem cover177 : c177.toFinset ⊆ c162.toFinset ∪ c176.toFinset := by decide
private def c178 : List Nat := [320, 341, 357, 370, 385, 400, 415, 1210, 1225, 1240, 832, 816, 1071, 1086, 1345, 1324]
private theorem ok178 : cycleOK c178 = true := by decide
private def c179 : List Nat := [320, 341, 1706, 1691, 1155, 1140, 615, 639, 652, 847, 832, 816, 1071, 1086, 1345, 1324]
private theorem ok179 : cycleOK c179 = true := by decide
private def c180 : List Nat := [341, 357, 370, 385, 400, 415, 1210, 1225, 1240, 832, 847, 652, 639, 615, 1140, 1155, 1691, 1706]
private theorem ok180 : cycleOK c180 = true := by decide
private theorem cover180 : c180.toFinset ⊆ c178.toFinset ∪ c179.toFinset := by decide
private def c181 : List Nat := [99, 118, 130, 1225, 1210, 415, 400, 385, 370, 357, 341, 1706, 1691, 1155, 1176, 1006, 991, 1846, 1831, 1816]
private theorem ok181 : cycleOK c181 = true := by decide
private theorem cover181 : c181.toFinset ⊆ c180.toFinset ∪ c165.toFinset := by decide
private def c182 : List Nat := [118, 130, 1225, 1210, 415, 400, 385, 370, 357, 341, 1706, 1691, 1155, 1176, 1191, 1386, 1368, 1353, 1338, 1332, 328, 313]
private theorem ok182 : cycleOK c182 = true := by decide
private theorem cover182 : c182.toFinset ⊆ c181.toFinset ∪ c168.toFinset := by decide
private def c183 : List Nat := [595, 608, 615, 639, 652, 847, 862, 1867, 1852, 997, 1012, 1024, 718, 728, 1585, 1600]
private theorem ok183 : cycleOK c183 = true := by decide
private def c184 : List Nat := [118, 130, 1225, 1240, 832, 847, 862, 1867, 1852, 997, 1012, 1024, 718, 703, 298, 313]
private theorem ok184 : cycleOK c184 = true := by decide
private def c185 : List Nat := [118, 130, 1225, 1240, 832, 847, 652, 639, 615, 608, 595, 1600, 1585, 728, 718, 703, 298, 313]
private theorem ok185 : cycleOK c185 = true := by decide
private theorem cover185 : c185.toFinset ⊆ c183.toFinset ∪ c184.toFinset := by decide
private def c186 : List Nat := [99, 118, 313, 298, 703, 718, 728, 1585, 1600, 595, 608, 615, 1140, 1155, 1176, 1006, 991, 1846, 1831, 1816]
private theorem ok186 : cycleOK c186 = true := by decide
private theorem cover186 : c186.toFinset ⊆ c185.toFinset ∪ c165.toFinset := by decide
private def c187 : List Nat := [53, 68, 83, 608, 615, 1140, 1155, 1691, 1671, 1656, 1641, 156, 171, 188, 1043, 1058]
private theorem ok187 : cycleOK c187 = true := by decide
private def c188 : List Nat := [53, 68, 83, 608, 615, 639, 652, 847, 832, 1240, 1225, 130, 141, 156, 171, 188, 1043, 1058]
private theorem ok188 : cycleOK c188 = true := by decide
private theorem cover188 : c188.toFinset ⊆ c163.toFinset ∪ c187.toFinset := by decide
private def c189 : List Nat := [53, 68, 83, 608, 595, 1600, 1585, 728, 718, 703, 298, 313, 118, 130, 141, 156, 171, 188, 1043, 1058]
private theorem ok189 : cycleOK c189 = true := by decide
private theorem cover189 : c189.toFinset ⊆ c185.toFinset ∪ c188.toFinset := by decide
private def c190 : List Nat := [53, 68, 83, 608, 615, 1140, 1155, 1176, 1006, 991, 1846, 1831, 1816, 99, 118, 130, 141, 156, 171, 188, 1043, 1058]
private theorem ok190 : cycleOK c190 = true := by decide
private theorem cover190 : c190.toFinset ⊆ c186.toFinset ∪ c189.toFinset := by decide
private def c191 : List Nat := [53, 68, 83, 608, 615, 1140, 1155, 1691, 1706, 341, 357, 370, 385, 400, 415, 1210, 1225, 130, 141, 156, 171, 188, 1043, 1058]
private theorem ok191 : cycleOK c191 = true := by decide
private theorem cover191 : c191.toFinset ⊆ c182.toFinset ∪ c190.toFinset := by decide
private def c192 : List Nat := [130, 141, 156, 1641, 1626, 1611, 1356, 1341, 1320, 1305, 1290, 976, 991, 1006, 1176, 1155, 1691, 1706, 341, 357, 370, 385, 400, 415, 1210, 1225]
private theorem ok192 : cycleOK c192 = true := by decide
private theorem cover192 : c192.toFinset ⊆ c177.toFinset ∪ c191.toFinset := by decide
private def c193 : List Nat := [130, 141, 156, 1641, 1626, 1611, 1356, 1341, 1082, 1095, 1510, 1522, 1535, 1550, 1565, 1584, 727, 742, 907, 897, 882, 357, 370, 385, 400, 415, 1210, 1225]
private theorem ok193 : cycleOK c193 = true := by decide
private theorem cover193 : c193.toFinset ⊆ c147.toFinset ∪ c192.toFinset := by decide
private def c194 : List Nat := [130, 141, 156, 1641, 1626, 1611, 1356, 1341, 1082, 1095, 1510, 1522, 1837, 1822, 1813, 778, 793, 806, 817, 1072, 1057, 1042, 187, 197, 370, 385, 400, 415, 1210, 1225]
private theorem ok194 : cycleOK c194 = true := by decide
private theorem cover194 : c194.toFinset ⊆ c115.toFinset ∪ c193.toFinset := by decide
private def c195 : List Nat := [105, 132, 1227, 1242, 834, 849, 654, 666, 1761, 1746, 1731, 1716, 1701, 336, 315, 300]
private theorem ok195 : cycleOK c195 = true := by decide
private def c196 : List Nat := [105, 132, 1227, 1242, 834, 849, 654, 641, 476, 491, 495, 510, 525, 270, 285, 300]
private theorem ok196 : cycleOK c196 = true := by decide
private def c197 : List Nat := [270, 285, 300, 315, 336, 1701, 1716, 1731, 1746, 1761, 666, 654, 641, 476, 491, 495, 510, 525]
private theorem ok197 : cycleOK c197 = true := by decide
private theorem cover197 : c197.toFinset ⊆ c195.toFinset ∪ c196.toFinset := by decide
private def c198 : List Nat := [213, 228, 1263, 1248, 1564, 1549, 1534, 495, 491, 476, 641, 654, 666, 1761, 1776, 1788]
private theorem ok198 : cycleOK c198 = true := by decide
private def c199 : List Nat := [198, 213, 228, 1263, 1248, 1564, 1549, 1534, 495, 510, 525, 540, 555, 581, 386, 371]
private theorem ok199 : cycleOK c199 = true := by decide
private def c200 : List Nat := [198, 213, 1788, 1776, 1761, 666, 654, 641, 476, 491, 495, 510, 525, 540, 555, 581, 386, 371]
private theorem ok200 : cycleOK c200 = true := by decide
private theorem cover200 : c200.toFinset ⊆ c198.toFinset ∪ c199.toFinset := by decide
private def c201 : List Nat := [198, 213, 1788, 1776, 1761, 1746, 1731, 1716, 1701, 336, 315, 300, 285, 270, 525, 540, 555, 581, 386, 371]
private theorem ok201 : cycleOK c201 = true := by decide
private theorem cover201 : c201.toFinset ⊆ c197.toFinset ∪ c200.toFinset := by decide
private def c202 : List Nat := [950, 965, 976, 1290, 1305, 1320, 1341, 1082, 1095, 1510, 1522, 1535, 1550, 1715, 1730, 1745]
private theorem ok202 : cycleOK c202 = true := by decide
private def c203 : List Nat := [240, 255, 270, 525, 540, 555, 965, 976, 1290, 1305, 1320, 1341, 1082, 1095, 1110, 1125]
private theorem ok203 : cycleOK c203 = true := by decide
private def c204 : List Nat := [240, 255, 270, 525, 540, 555, 965, 950, 1745, 1730, 1715, 1550, 1535, 1522, 1510, 1095, 1110, 1125]
private theorem ok204 : cycleOK c204 = true := by decide
private theorem cover204 : c204.toFinset ⊆ c202.toFinset ∪ c203.toFinset := by decide
private def c205 : List Nat := [198, 213, 1788, 1813, 778, 763, 748, 913, 929, 935, 950, 965, 555, 581, 386, 371]
private theorem ok205 : cycleOK c205 = true := by decide
private def c206 : List Nat := [198, 213, 1788, 1813, 1822, 1837, 1522, 1535, 1550, 1715, 1730, 1745, 950, 965, 555, 581, 386, 371]
private theorem ok206 : cycleOK c206 = true := by decide
private theorem cover206 : c206.toFinset ⊆ c10.toFinset ∪ c205.toFinset := by decide
private def c207 : List Nat := [198, 213, 1788, 1813, 1822, 1837, 1522, 1510, 1095, 1110, 1125, 240, 255, 270, 525, 540, 555, 581, 386, 371]
private theorem ok207 : cycleOK c207 = true := by decide
private theorem cover207 : c207.toFinset ⊆ c204.toFinset ∪ c206.toFinset := by decide
private def c208 : List Nat := [240, 255, 270, 285, 300, 315, 336, 1701, 1716, 1731, 1746, 1761, 1776, 1788, 1813, 1822, 1837, 1522, 1510, 1095, 1110, 1125]
private theorem ok208 : cycleOK c208 = true := by decide
private theorem cover208 : c208.toFinset ⊆ c201.toFinset ∪ c207.toFinset := by decide
private def c209 : List Nat := [36, 51, 66, 1431, 1446, 1275, 1260, 225, 240, 1125, 1110, 915, 936, 951, 1746, 1731]
private theorem ok209 : cycleOK c209 = true := by decide
private def c210 : List Nat := [21, 36, 1731, 1746, 951, 936, 915, 1110, 1125, 1140, 1155, 1176, 1191, 1206, 411, 426]
private theorem ok210 : cycleOK c210 = true := by decide
private def c211 : List Nat := [21, 36, 51, 66, 1431, 1446, 1275, 1260, 225, 240, 1125, 1140, 1155, 1176, 1191, 1206, 411, 426]
private theorem ok211 : cycleOK c211 = true := by decide
private theorem cover211 : c211.toFinset ⊆ c209.toFinset ∪ c210.toFinset := by decide
private def c212 : List Nat := [595, 608, 615, 1140, 1125, 1110, 915, 936, 951, 1746, 1731, 1716, 1551, 1566, 1585, 1600]
private theorem ok212 : cycleOK c212 = true := by decide
private def c213 : List Nat := [21, 36, 1731, 1716, 1551, 1566, 1585, 1600, 595, 608, 615, 1140, 1155, 1176, 1191, 1206, 411, 426]
private theorem ok213 : cycleOK c213 = true := by decide
private theorem cover213 : c213.toFinset ⊆ c212.toFinset ∪ c210.toFinset := by decide
private def c214 : List Nat := [36, 51, 66, 1431, 1446, 1275, 1260, 225, 240, 1125, 1140, 615, 608, 595, 1600, 1585, 1566, 1551, 1716, 1731]
private theorem ok214 : cycleOK c214 = true := by decide
private theorem cover214 : c214.toFinset ⊆ c211.toFinset ∪ c213.toFinset := by decide
private def c215 : List Nat := [240, 255, 270, 285, 300, 315, 336, 352, 877, 862, 847, 652, 639, 615, 1140, 1125]
private theorem ok215 : cycleOK c215 = true := by decide
private def c216 : List Nat := [240, 255, 270, 285, 300, 315, 336, 1701, 1716, 1731, 1746, 951, 936, 915, 1110, 1125]
private theorem ok216 : cycleOK c216 = true := by decide
private def c217 : List Nat := [336, 352, 877, 862, 847, 652, 639, 615, 1140, 1125, 1110, 915, 936, 951, 1746, 1731, 1716, 1701]
private theorem ok217 : cycleOK c217 = true := by decide
private theorem cover217 : c217.toFinset ⊆ c215.toFinset ∪ c216.toFinset := by decide
private def c218 : List Nat := [21, 36, 1731, 1716, 1701, 336, 352, 877, 862, 847, 652, 639, 615, 1140, 1155, 1176, 1191, 1206, 411, 426]
private theorem ok218 : cycleOK c218 = true := by decide
private theorem cover218 : c218.toFinset ⊆ c217.toFinset ∪ c213.toFinset := by decide
private def c219 : List Nat := [36, 51, 66, 1431, 1446, 1275, 1260, 225, 240, 1125, 1140, 615, 639, 652, 847, 862, 877, 352, 336, 1701, 1716, 1731]
private theorem ok219 : cycleOK c219 = true := by decide
private theorem cover219 : c219.toFinset ⊆ c214.toFinset ∪ c218.toFinset := by decide
private def c220 : List Nat := [336, 352, 877, 862, 847, 652, 639, 615, 1140, 1125, 1110, 1095, 1510, 1522, 1837, 1822, 1813, 1788, 1776, 1761, 1746, 1731, 1716, 1701]
private theorem ok220 : cycleOK c220 = true := by decide
private theorem cover220 : c220.toFinset ⊆ c208.toFinset ∪ c219.toFinset := by decide
private def c221 : List Nat := [415, 430, 445, 460, 1315, 1330, 1336, 1351, 1606, 1591, 1576, 1572, 1256, 1240, 1225, 1210]
private theorem ok221 : cycleOK c221 = true := by decide
private def c222 : List Nat := [415, 430, 445, 460, 1315, 1300, 986, 960, 565, 550, 805, 816, 832, 1240, 1225, 1210]
private theorem ok222 : cycleOK c222 = true := by decide
private def c223 : List Nat := [550, 565, 960, 986, 1300, 1315, 1330, 1336, 1351, 1606, 1591, 1576, 1572, 1256, 1240, 832, 816, 805]
private theorem ok223 : cycleOK c223 = true := by decide
private theorem cover223 : c223.toFinset ⊆ c221.toFinset ∪ c222.toFinset := by decide
private def c224 : List Nat := [250, 265, 280, 295, 700, 685, 666, 1761, 1776, 1366, 1351, 1336, 1092, 1105, 1120, 1135]
private theorem ok224 : cycleOK c224 = true := by decide
private def c225 : List Nat := [250, 265, 280, 535, 550, 565, 960, 986, 1300, 1315, 1330, 1336, 1092, 1105, 1120, 1135]
private theorem ok225 : cycleOK c225 = true := by decide
private def c226 : List Nat := [280, 295, 700, 685, 666, 1761, 1776, 1366, 1351, 1336, 1330, 1315, 1300, 986, 960, 565, 550, 535]
private theorem ok226 : cycleOK c226 = true := by decide
private theorem cover226 : c226.toFinset ⊆ c224.toFinset ∪ c225.toFinset := by decide
private def c227 : List Nat := [280, 295, 700, 685, 666, 1761, 1776, 1366, 1351, 1606, 1591, 1576, 1572, 1256, 1240, 832, 816, 805, 550, 535]
private theorem ok227 : cycleOK c227 = true := by decide
private theorem cover227 : c227.toFinset ⊆ c223.toFinset ∪ c226.toFinset := by decide
private def c228 : List Nat := [6, 21, 36, 51, 66, 81, 606, 628, 637, 472, 487, 171, 156, 1641, 1626, 1881]
private theorem ok228 : cycleOK c228 = true := by decide
private def c229 : List Nat := [6, 21, 36, 51, 1056, 1071, 816, 832, 1240, 1225, 130, 141, 156, 1641, 1626, 1881]
private theorem ok229 : cycleOK c229 = true := by decide
private def c230 : List Nat := [51, 66, 81, 606, 628, 637, 472, 487, 171, 156, 141, 130, 1225, 1240, 832, 816, 1071, 1056]
private theorem ok230 : cycleOK c230 = true := by decide
private theorem cover230 : c230.toFinset ⊆ c228.toFinset ∪ c229.toFinset := by decide
private def c231 : List Nat := [6, 21, 36, 1731, 1746, 1761, 1776, 1788, 213, 198, 188, 171, 156, 1641, 1626, 1881]
private theorem ok231 : cycleOK c231 = true := by decide
private def c232 : List Nat := [36, 51, 66, 81, 606, 628, 637, 472, 487, 171, 188, 198, 213, 1788, 1776, 1761, 1746, 1731]
private theorem ok232 : cycleOK c232 = true := by decide
private theorem cover232 : c232.toFinset ⊆ c228.toFinset ∪ c231.toFinset := by decide
private def c233 : List Nat := [36, 51, 1056, 1071, 816, 832, 1240, 1225, 130, 141, 156, 171, 188, 198, 213, 1788, 1776, 1761, 1746, 1731]
private theorem ok233 : cycleOK c233 = true := by decide
private theorem cover233 : c233.toFinset ⊆ c230.toFinset ∪ c232.toFinset := by decide
private def c234 : List Nat := [130, 141, 156, 171, 188, 198, 213, 1788, 1776, 1761, 666, 685, 700, 295, 280, 535, 550, 805, 816, 832, 1240, 1225]
private theorem ok234 : cycleOK c234 = true := by decide
private theorem cover234 : c234.toFinset ⊆ c227.toFinset ∪ c233.toFinset := by decide
private def c235 : List Nat := [342, 358, 371, 386, 401, 1496, 1481, 679, 694, 709, 734, 1576, 1572, 1557, 1722, 1707]
private theorem ok235 : cycleOK c235 = true := by decide
private def c236 : List Nat := [321, 342, 358, 371, 386, 401, 1496, 1481, 679, 660, 648, 635, 470, 455, 1310, 1325]
private theorem ok236 : cycleOK c236 = true := by decide
private def c237 : List Nat := [321, 342, 1707, 1722, 1557, 1572, 1576, 734, 709, 694, 679, 660, 648, 635, 470, 455, 1310, 1325]
private theorem ok237 : cycleOK c237 = true := by decide
private theorem cover237 : c237.toFinset ⊆ c235.toFinset ∪ c236.toFinset := by decide
private def c238 : List Nat := [816, 832, 1240, 1256, 1271, 1286, 1442, 1427, 1412, 893, 903, 919, 1114, 1099, 1086, 1071]
private theorem ok238 : cycleOK c238 = true := by decide
private def c239 : List Nat := [169, 186, 1041, 1056, 1071, 1086, 1099, 1114, 919, 903, 893, 1412, 1404, 519, 504, 485]
private theorem ok239 : cycleOK c239 = true := by decide
private def c240 : List Nat := [169, 186, 1041, 1056, 1071, 816, 832, 1240, 1256, 1271, 1286, 1442, 1427, 1412, 1404, 519, 504, 485]
private theorem ok240 : cycleOK c240 = true := by decide
private theorem cover240 : c240.toFinset ⊆ c238.toFinset ∪ c239.toFinset := by decide
private def c241 : List Nat := [169, 186, 1041, 1056, 1071, 816, 832, 1240, 1256, 1572, 1557, 1722, 1707, 342, 321, 1325, 1310, 455, 470, 485]
private theorem ok241 : cycleOK c241 = true := by decide
private theorem cover241 : c241.toFinset ⊆ c237.toFinset ∪ c240.toFinset := by decide
private def c242 : List Nat := [111, 123, 149, 936, 915, 1110, 1125, 240, 225, 1260, 1275, 1295, 1310, 1325, 321, 306]
private theorem ok242 : cycleOK c242 = true := by decide
private def c243 : List Nat := [36, 51, 66, 1431, 1446, 1275, 1295, 1310, 1325, 321, 306, 111, 123, 149, 936, 951, 1746, 1731]
private theorem ok243 : cycleOK c243 = true := by decide
private theorem cover243 : c243.toFinset ⊆ c242.toFinset ∪ c209.toFinset := by decide
private def c244 : List Nat := [6, 261, 276, 291, 306, 321, 342, 358, 371, 198, 188, 171, 156, 1641, 1626, 1881]
private theorem ok244 : cycleOK c244 = true := by decide
private def c245 : List Nat := [6, 21, 36, 1731, 1746, 1761, 1776, 1788, 213, 198, 371, 358, 342, 321, 306, 291, 276, 261]
private theorem ok245 : cycleOK c245 = true := by decide
private theorem cover245 : c245.toFinset ⊆ c231.toFinset ∪ c244.toFinset := by decide
private def c246 : List Nat := [36, 51, 66, 1431, 1446, 1275, 1295, 1310, 1325, 321, 342, 358, 371, 198, 213, 1788, 1776, 1761, 1746, 1731]
private theorem ok246 : cycleOK c246 = true := by decide
private theorem cover246 : c246.toFinset ⊆ c243.toFinset ∪ c245.toFinset := by decide
private def c247 : List Nat := [36, 51, 1056, 1071, 816, 832, 1240, 1256, 1572, 1557, 1722, 1707, 342, 358, 371, 198, 213, 1788, 1776, 1761, 1746, 1731]
private theorem ok247 : cycleOK c247 = true := by decide
private theorem cover247 : c247.toFinset ⊆ c241.toFinset ∪ c246.toFinset := by decide
private def c248 : List Nat := [198, 213, 1788, 1776, 1761, 666, 685, 700, 295, 280, 535, 550, 805, 816, 832, 1240, 1256, 1572, 1557, 1722, 1707, 342, 358, 371]
private theorem ok248 : cycleOK c248 = true := by decide
private theorem cover248 : c248.toFinset ⊆ c234.toFinset ∪ c247.toFinset := by decide
private def c249 : List Nat := [280, 295, 700, 685, 666, 1761, 1776, 1788, 1813, 1822, 1837, 1522, 1510, 1095, 1110, 1125, 1140, 615, 639, 652, 847, 832, 816, 805, 550, 535]
private theorem ok249 : cycleOK c249 = true := by decide
private theorem cover249 : c249.toFinset ⊆ c220.toFinset ∪ c248.toFinset := by decide
private def c250 : List Nat := [105, 132, 143, 930, 924, 1119, 1134, 249, 234, 1269, 1284, 1304, 1319, 1334, 315, 300]
private theorem ok250 : cycleOK c250 = true := by decide
private def c251 : List Nat := [30, 45, 60, 1425, 1440, 1284, 1269, 234, 249, 1134, 1119, 924, 930, 945, 1740, 1725]
private theorem ok251 : cycleOK c251 = true := by decide
private def c252 : List Nat := [30, 45, 60, 1425, 1440, 1284, 1304, 1319, 1334, 315, 300, 105, 132, 143, 930, 945, 1740, 1725]
private theorem ok252 : cycleOK c252 = true := by decide
private theorem cover252 : c252.toFinset ⊆ c250.toFinset ∪ c251.toFinset := by decide
private def c253 : List Nat := [0, 15, 30, 1725, 1740, 1755, 1770, 1797, 222, 207, 182, 165, 150, 1635, 1620, 1875]
private theorem ok253 : cycleOK c253 = true := by decide
private def c254 : List Nat := [0, 255, 270, 285, 300, 315, 336, 352, 365, 207, 182, 165, 150, 1635, 1620, 1875]
private theorem ok254 : cycleOK c254 = true := by decide
private def c255 : List Nat := [0, 15, 30, 1725, 1740, 1755, 1770, 1797, 222, 207, 365, 352, 336, 315, 300, 285, 270, 255]
private theorem ok255 : cycleOK c255 = true := by decide
private theorem cover255 : c255.toFinset ⊆ c253.toFinset ∪ c254.toFinset := by decide
private def c256 : List Nat := [30, 45, 60, 1425, 1440, 1284, 1304, 1319, 1334, 315, 336, 352, 365, 207, 222, 1797, 1770, 1755, 1740, 1725]
private theorem ok256 : cycleOK c256 = true := by decide
private theorem cover256 : c256.toFinset ⊆ c252.toFinset ∪ c255.toFinset := by decide
private def c257 : List Nat := [105, 132, 143, 930, 945, 960, 986, 1001, 1016, 1171, 1165, 1686, 1701, 336, 315, 300]
private theorem ok257 : cycleOK c257 = true := by decide
private def c258 : List Nat := [105, 132, 143, 930, 945, 1740, 1755, 1770, 1797, 222, 207, 365, 352, 336, 315, 300]
private theorem ok258 : cycleOK c258 = true := by decide
private def c259 : List Nat := [207, 222, 1797, 1770, 1755, 1740, 945, 960, 986, 1001, 1016, 1171, 1165, 1686, 1701, 336, 352, 365]
private theorem ok259 : cycleOK c259 = true := by decide
private theorem cover259 : c259.toFinset ⊆ c257.toFinset ∪ c258.toFinset := by decide
private def c260 : List Nat := [0, 15, 30, 1725, 1740, 945, 960, 986, 1001, 1016, 1171, 1165, 1686, 1701, 336, 315, 300, 285, 270, 255]
private theorem ok260 : cycleOK c260 = true := by decide
private theorem cover260 : c260.toFinset ⊆ c259.toFinset ∪ c255.toFinset := by decide
private def c261 : List Nat := [30, 45, 60, 1425, 1440, 1284, 1304, 1319, 1334, 315, 336, 1701, 1686, 1165, 1171, 1016, 1001, 986, 960, 945, 1740, 1725]
private theorem ok261 : cycleOK c261 = true := by decide
private theorem cover261 : c261.toFinset ⊆ c256.toFinset ∪ c260.toFinset := by decide
private def c262 : List Nat := [550, 565, 960, 986, 1300, 1280, 1451, 1436, 1421, 887, 912, 747, 762, 777, 792, 805]
private theorem ok262 : cycleOK c262 = true := by decide
private def c263 : List Nat := [747, 762, 777, 792, 805, 816, 832, 1240, 1225, 1210, 1195, 1390, 1398, 1421, 887, 912]
private theorem ok263 : cycleOK c263 = true := by decide
private def c264 : List Nat := [550, 565, 960, 986, 1300, 1280, 1451, 1436, 1421, 1398, 1390, 1195, 1210, 1225, 1240, 832, 816, 805]
private theorem ok264 : cycleOK c264 = true := by decide
private theorem cover264 : c264.toFinset ⊆ c262.toFinset ∪ c263.toFinset := by decide
private def c265 : List Nat := [163, 178, 494, 498, 513, 1398, 1421, 887, 912, 747, 762, 777, 792, 1678, 1663, 1648]
private theorem ok265 : cycleOK c265 = true := by decide
private def c266 : List Nat := [163, 178, 494, 498, 513, 1398, 1390, 1195, 1210, 1225, 1240, 832, 816, 805, 792, 1678, 1663, 1648]
private theorem ok266 : cycleOK c266 = true := by decide
private theorem cover266 : c266.toFinset ⊆ c263.toFinset ∪ c265.toFinset := by decide
private def c267 : List Nat := [163, 178, 494, 498, 513, 1398, 1421, 1436, 1451, 1280, 1300, 986, 960, 565, 550, 805, 792, 1678, 1663, 1648]
private theorem ok267 : cycleOK c267 = true := by decide
private theorem cover267 : c267.toFinset ⊆ c264.toFinset ∪ c266.toFinset := by decide
private def c268 : List Nat := [178, 180, 1035, 1020, 1008, 1178, 1193, 1388, 1370, 1355, 1340, 1334, 1319, 464, 479, 494]
private theorem ok268 : cycleOK c268 = true := by decide
private def c269 : List Nat := [101, 105, 300, 315, 1334, 1340, 1355, 1370, 1388, 1193, 1178, 1008, 993, 1848, 1833, 1818]
private theorem ok269 : cycleOK c269 = true := by decide
private def c270 : List Nat := [101, 105, 300, 315, 1334, 1319, 464, 479, 494, 178, 180, 1035, 1020, 1008, 993, 1848, 1833, 1818]
private theorem ok270 : cycleOK c270 = true := by decide
private theorem cover270 : c270.toFinset ⊆ c268.toFinset ∪ c269.toFinset := by decide
private def c271 : List Nat := [101, 105, 132, 143, 930, 945, 1740, 1755, 660, 648, 843, 858, 1863, 1848, 1833, 1818]
private theorem ok271 : cycleOK c271 = true := by decide
private def c272 : List Nat := [30, 45, 1050, 1035, 1020, 1008, 993, 1848, 1863, 858, 843, 648, 660, 1755, 1740, 1725]
private theorem ok272 : cycleOK c272 = true := by decide
private def c273 : List Nat := [30, 45, 1050, 1035, 1020, 1008, 993, 1848, 1833, 1818, 101, 105, 132, 143, 930, 945, 1740, 1725]
private theorem ok273 : cycleOK c273 = true := by decide
private theorem cover273 : c273.toFinset ⊆ c271.toFinset ∪ c272.toFinset := by decide
private def c274 : List Nat := [30, 45, 1050, 1035, 180, 178, 494, 479, 464, 1319, 1334, 315, 300, 105, 132, 143, 930, 945, 1740, 1725]
private theorem ok274 : cycleOK c274 = true := by decide
private theorem cover274 : c274.toFinset ⊆ c270.toFinset ∪ c273.toFinset := by decide
private def c275 : List Nat := [105, 132, 143, 930, 945, 960, 565, 550, 805, 792, 1678, 1663, 1648, 163, 178, 494, 479, 464, 1319, 1334, 315, 300]
private theorem ok275 : cycleOK c275 = true := by decide
private theorem cover275 : c275.toFinset ⊆ c267.toFinset ∪ c274.toFinset := by decide
private def c276 : List Nat := [163, 178, 494, 479, 464, 1319, 1334, 315, 336, 1701, 1686, 1165, 1171, 1016, 1001, 986, 960, 565, 550, 805, 792, 1678, 1663, 1648]
private theorem ok276 : cycleOK c276 = true := by decide
private theorem cover276 : c276.toFinset ⊆ c261.toFinset ∪ c275.toFinset := by decide
private def c277 : List Nat := [340, 356, 881, 866, 1871, 1856, 1001, 1016, 1028, 707, 732, 1589, 1570, 1555, 1720, 1705]
private theorem ok277 : cycleOK c277 = true := by decide
private def c278 : List Nat := [109, 121, 1216, 1201, 1186, 1171, 1016, 1001, 1856, 1871, 866, 881, 356, 340, 319, 304]
private theorem ok278 : cycleOK c278 = true := by decide
private def c279 : List Nat := [109, 121, 1216, 1201, 1186, 1171, 1016, 1028, 707, 732, 1589, 1570, 1555, 1720, 1705, 340, 319, 304]
private theorem ok279 : cycleOK c279 = true := by decide
private theorem cover279 : c279.toFinset ⊆ c277.toFinset ∪ c278.toFinset := by decide
private def c280 : List Nat := [109, 121, 147, 934, 928, 912, 747, 732, 1589, 1570, 1555, 1720, 1705, 340, 319, 304]
private theorem ok280 : cycleOK c280 = true := by decide
private def c281 : List Nat := [60, 75, 90, 109, 304, 319, 340, 1705, 1720, 1555, 1570, 1254, 1269, 1284, 1440, 1425]
private theorem ok281 : cycleOK c281 = true := by decide
private def c282 : List Nat := [60, 75, 90, 109, 121, 147, 934, 928, 912, 747, 732, 1589, 1570, 1254, 1269, 1284, 1440, 1425]
private theorem ok282 : cycleOK c282 = true := by decide
private theorem cover282 : c282.toFinset ⊆ c280.toFinset ∪ c281.toFinset := by decide
private def c283 : List Nat := [60, 75, 90, 109, 121, 1216, 1201, 1186, 1171, 1016, 1028, 707, 732, 1589, 1570, 1254, 1269, 1284, 1440, 1425]
private theorem ok283 : cycleOK c283 = true := by decide
private theorem cover283 : c283.toFinset ⊆ c279.toFinset ∪ c282.toFinset := by decide
private def c284 : List Nat := [550, 565, 960, 945, 1740, 1755, 1770, 1375, 1393, 1198, 1183, 1162, 1683, 1678, 792, 805]
private theorem ok284 : cycleOK c284 = true := by decide
private def c285 : List Nat := [30, 45, 60, 75, 600, 622, 1147, 1162, 1183, 1198, 1393, 1375, 1770, 1755, 1740, 1725]
private theorem ok285 : cycleOK c285 = true := by decide
private def c286 : List Nat := [30, 45, 60, 75, 600, 622, 1147, 1162, 1683, 1678, 792, 805, 550, 565, 960, 945, 1740, 1725]
private theorem ok286 : cycleOK c286 = true := by decide
private theorem cover286 : c286.toFinset ⊆ c284.toFinset ∪ c285.toFinset := by decide
private def c287 : List Nat := [13, 268, 253, 1138, 1123, 1108, 1080, 1065, 1050, 1035, 180, 178, 163, 1648, 1633, 1888]
private theorem ok287 : cycleOK c287 = true := by decide
private def c288 : List Nat := [13, 268, 253, 1138, 1123, 928, 912, 747, 762, 777, 792, 1678, 1663, 1648, 1633, 1888]
private theorem ok288 : cycleOK c288 = true := by decide
private def c289 : List Nat := [163, 178, 180, 1035, 1050, 1065, 1080, 1108, 1123, 928, 912, 747, 762, 777, 792, 1678, 1663, 1648]
private theorem ok289 : cycleOK c289 = true := by decide
private theorem cover289 : c289.toFinset ⊆ c287.toFinset ∪ c288.toFinset := by decide
private def c290 : List Nat := [45, 60, 75, 600, 622, 1147, 1162, 1683, 1678, 792, 777, 762, 747, 912, 928, 1123, 1108, 1080, 1065, 1050]
private theorem ok290 : cycleOK c290 = true := by decide
private theorem cover290 : c290.toFinset ⊆ c286.toFinset ∪ c289.toFinset := by decide
private def c291 : List Nat := [45, 60, 75, 90, 109, 121, 1216, 1201, 1186, 1171, 1016, 1028, 707, 732, 747, 912, 928, 1123, 1108, 1080, 1065, 1050]
private theorem ok291 : cycleOK c291 = true := by decide
private theorem cover291 : c291.toFinset ⊆ c283.toFinset ∪ c290.toFinset := by decide
private def c292 : List Nat := [814, 830, 1238, 1254, 1269, 1284, 1440, 1425, 1410, 891, 901, 917, 1112, 1097, 1084, 1069]
private theorem ok292 : cycleOK c292 = true := by decide
private def c293 : List Nat := [167, 184, 1039, 1054, 1069, 1084, 1097, 1112, 917, 901, 891, 1410, 1402, 517, 502, 483]
private theorem ok293 : cycleOK c293 = true := by decide
private def c294 : List Nat := [167, 184, 1039, 1054, 1069, 814, 830, 1238, 1254, 1269, 1284, 1440, 1425, 1410, 1402, 517, 502, 483]
private theorem ok294 : cycleOK c294 = true := by decide
private theorem cover294 : c294.toFinset ⊆ c292.toFinset ∪ c293.toFinset := by decide
private def c295 : List Nat := [340, 356, 369, 384, 399, 1494, 1479, 677, 692, 707, 732, 1589, 1570, 1555, 1720, 1705]
private theorem ok295 : cycleOK c295 = true := by decide
private def c296 : List Nat := [319, 340, 356, 369, 384, 399, 1494, 1479, 677, 673, 646, 633, 468, 453, 1308, 1323]
private theorem ok296 : cycleOK c296 = true := by decide
private def c297 : List Nat := [319, 340, 1705, 1720, 1555, 1570, 1589, 732, 707, 692, 677, 673, 646, 633, 468, 453, 1308, 1323]
private theorem ok297 : cycleOK c297 = true := by decide
private theorem cover297 : c297.toFinset ⊆ c295.toFinset ∪ c296.toFinset := by decide
private def c298 : List Nat := [468, 483, 502, 517, 1402, 1410, 1425, 1440, 1284, 1269, 1254, 1570, 1589, 732, 707, 692, 677, 673, 646, 633]
private theorem ok298 : cycleOK c298 = true := by decide
private theorem cover298 : c298.toFinset ⊆ c294.toFinset ∪ c297.toFinset := by decide
private def c299 : List Nat := [220, 235, 1270, 1255, 1571, 1556, 1541, 502, 483, 468, 633, 646, 673, 1768, 1783, 1795]
private theorem ok299 : cycleOK c299 = true := by decide
private def c300 : List Nat := [205, 220, 235, 1270, 1255, 1571, 1556, 1541, 502, 517, 532, 547, 562, 573, 378, 363]
private theorem ok300 : cycleOK c300 = true := by decide
private def c301 : List Nat := [205, 220, 1795, 1783, 1768, 673, 646, 633, 468, 483, 502, 517, 532, 547, 562, 573, 378, 363]
private theorem ok301 : cycleOK c301 = true := by decide
private theorem cover301 : c301.toFinset ⊆ c299.toFinset ∪ c300.toFinset := by decide
private def c302 : List Nat := [45, 60, 1425, 1410, 1402, 517, 532, 547, 562, 573, 378, 363, 205, 180, 1035, 1050]
private theorem ok302 : cycleOK c302 = true := by decide
private def c303 : List Nat := [45, 60, 1425, 1410, 1402, 517, 502, 1541, 1556, 1571, 1255, 1270, 235, 220, 205, 180, 1035, 1050]
private theorem ok303 : cycleOK c303 = true := by decide
private theorem cover303 : c303.toFinset ⊆ c300.toFinset ∪ c302.toFinset := by decide
private def c304 : List Nat := [45, 60, 1425, 1410, 1402, 517, 502, 483, 468, 633, 646, 673, 1768, 1783, 1795, 220, 205, 180, 1035, 1050]
private theorem ok304 : cycleOK c304 = true := by decide
private theorem cover304 : c304.toFinset ⊆ c301.toFinset ∪ c303.toFinset := by decide
private def c305 : List Nat := [45, 60, 1425, 1440, 1284, 1269, 1254, 1570, 1589, 732, 707, 692, 677, 673, 1768, 1783, 1795, 220, 205, 180, 1035, 1050]
private theorem ok305 : cycleOK c305 = true := by decide
private theorem cover305 : c305.toFinset ⊆ c298.toFinset ∪ c304.toFinset := by decide
private def c306 : List Nat := [45, 60, 75, 90, 109, 121, 1216, 1201, 1186, 1171, 1016, 1028, 707, 692, 677, 673, 1768, 1783, 1795, 220, 205, 180, 1035, 1050]
private theorem ok306 : cycleOK c306 = true := by decide
private theorem cover306 : c306.toFinset ⊆ c291.toFinset ∪ c305.toFinset := by decide
private def c307 : List Nat := [45, 60, 75, 90, 109, 121, 1216, 1201, 1186, 1171, 1016, 1001, 986, 960, 565, 550, 805, 792, 1678, 1663, 1648, 163, 178, 180, 1035, 1050]
private theorem ok307 : cycleOK c307 = true := by decide
private theorem cover307 : c307.toFinset ⊆ c276.toFinset ∪ c306.toFinset := by decide
private def c308 : List Nat := [45, 60, 75, 90, 1822, 1837, 1522, 1510, 1095, 1110, 1125, 1140, 615, 639, 652, 847, 832, 816, 805, 792, 1678, 1663, 1648, 163, 178, 180, 1035, 1050]
private theorem ok308 : cycleOK c308 = true := by decide
private theorem cover308 : c308.toFinset ⊆ c249.toFinset ∪ c307.toFinset := by decide
private def c309 : List Nat := [281, 296, 311, 326, 1330, 1336, 1351, 1366, 1776, 1788, 1813, 778, 793, 806, 551, 536]
private theorem ok309 : cycleOK c309 = true := by decide
private def c310 : List Nat := [506, 521, 536, 551, 566, 577, 586, 1591, 1606, 1351, 1336, 1092, 1105, 1505, 1517, 1530]
private theorem ok310 : cycleOK c310 = true := by decide
private def c311 : List Nat := [506, 521, 536, 551, 806, 793, 778, 1813, 1788, 1776, 1366, 1351, 1336, 1092, 1105, 1505, 1517, 1530]
private theorem ok311 : cycleOK c311 = true := by decide
private theorem cover311 : c311.toFinset ⊆ c309.toFinset ∪ c310.toFinset := by decide
private def c312 : List Nat := [951, 966, 977, 992, 1847, 1832, 1517, 1505, 1105, 1092, 1336, 1351, 1366, 1776, 1761, 1746]
private theorem ok312 : cycleOK c312 = true := by decide
private def c313 : List Nat := [171, 188, 198, 213, 1788, 1776, 1366, 1351, 1336, 1092, 1105, 1505, 1517, 1530, 506, 487]
private theorem ok313 : cycleOK c313 = true := by decide
private def c314 : List Nat := [171, 188, 198, 213, 1788, 1776, 1761, 1746, 951, 966, 977, 992, 1847, 1832, 1517, 1530, 506, 487]
private theorem ok314 : cycleOK c314 = true := by decide
private theorem cover314 : c314.toFinset ⊆ c312.toFinset ∪ c313.toFinset := by decide
private def c315 : List Nat := [506, 521, 536, 551, 806, 793, 778, 1813, 1788, 1776, 1761, 1746, 951, 966, 977, 992, 1847, 1832, 1517, 1530]
private theorem ok315 : cycleOK c315 = true := by decide
private theorem cover315 : c315.toFinset ⊆ c311.toFinset ∪ c314.toFinset := by decide
private def c316 : List Nat := [171, 188, 198, 213, 1788, 1776, 1366, 1384, 1189, 1174, 1168, 1153, 628, 637, 472, 487]
private theorem ok316 : cycleOK c316 = true := by decide
private def c317 : List Nat := [472, 487, 506, 1530, 1517, 1505, 1105, 1092, 1336, 1351, 1366, 1384, 1189, 1174, 1168, 1153, 628, 637]
private theorem ok317 : cycleOK c317 = true := by decide
private theorem cover317 : c317.toFinset ⊆ c313.toFinset ∪ c316.toFinset := by decide
private def c318 : List Nat := [472, 487, 506, 521, 536, 551, 806, 793, 778, 1813, 1788, 1776, 1366, 1384, 1189, 1174, 1168, 1153, 628, 637]
private theorem ok318 : cycleOK c318 = true := by decide
private theorem cover318 : c318.toFinset ⊆ c311.toFinset ∪ c317.toFinset := by decide
private def c319 : List Nat := [472, 487, 506, 1530, 1517, 1832, 1847, 992, 977, 966, 951, 1746, 1761, 1776, 1366, 1384, 1189, 1174, 1168, 1153, 628, 637]
private theorem ok319 : cycleOK c319 = true := by decide
private theorem cover319 : c319.toFinset ⊆ c315.toFinset ∪ c318.toFinset := by decide
private def c320 : List Nat := [141, 156, 171, 188, 198, 213, 1788, 1776, 1366, 1384, 1407, 1415, 896, 906, 922, 943]
private theorem ok320 : cycleOK c320 = true := by decide
private def c321 : List Nat := [141, 156, 171, 487, 472, 637, 628, 1153, 1168, 1174, 1189, 1384, 1407, 1415, 896, 906, 922, 943]
private theorem ok321 : cycleOK c321 = true := by decide
private theorem cover321 : c321.toFinset ⊆ c316.toFinset ∪ c320.toFinset := by decide
private def c322 : List Nat := [141, 156, 171, 487, 506, 1530, 1517, 1505, 1105, 1092, 1336, 1351, 1366, 1384, 1407, 1415, 896, 906, 922, 943]
private theorem ok322 : cycleOK c322 = true := by decide
private theorem cover322 : c322.toFinset ⊆ c317.toFinset ∪ c321.toFinset := by decide
private def c323 : List Nat := [141, 156, 171, 487, 506, 521, 536, 551, 806, 793, 778, 1813, 1788, 1776, 1366, 1384, 1407, 1415, 896, 906, 922, 943]
private theorem ok323 : cycleOK c323 = true := by decide
private theorem cover323 : c323.toFinset ⊆ c318.toFinset ∪ c322.toFinset := by decide
private def c324 : List Nat := [141, 156, 171, 487, 506, 1530, 1517, 1832, 1847, 992, 977, 966, 951, 1746, 1761, 1776, 1366, 1384, 1407, 1415, 896, 906, 922, 943]
private theorem ok324 : cycleOK c324 = true := by decide
private theorem cover324 : c324.toFinset ⊆ c319.toFinset ∪ c323.toFinset := by decide
private def c325 : List Nat := [130, 141, 943, 958, 973, 984, 999, 1014, 1026, 1041, 1056, 1071, 816, 832, 1240, 1225]
private theorem ok325 : cycleOK c325 = true := by decide
private def c326 : List Nat := [6, 21, 36, 51, 1056, 1041, 1026, 1014, 999, 984, 973, 958, 943, 141, 156, 1641, 1626, 1881]
private theorem ok326 : cycleOK c326 = true := by decide
private theorem cover326 : c326.toFinset ⊆ c325.toFinset ∪ c229.toFinset := by decide
private def c327 : List Nat := [51, 66, 81, 606, 628, 637, 472, 487, 171, 156, 141, 943, 958, 973, 984, 999, 1014, 1026, 1041, 1056]
private theorem ok327 : cycleOK c327 = true := by decide
private theorem cover327 : c327.toFinset ⊆ c230.toFinset ∪ c326.toFinset := by decide
private def c328 : List Nat := [36, 51, 1056, 1041, 1026, 1014, 999, 984, 973, 958, 943, 141, 156, 171, 188, 198, 213, 1788, 1776, 1761, 1746, 1731]
private theorem ok328 : cycleOK c328 = true := by decide
private theorem cover328 : c328.toFinset ⊆ c327.toFinset ∪ c233.toFinset := by decide
private def c329 : List Nat := [207, 222, 1797, 1770, 1375, 1360, 1345, 1086, 1071, 816, 832, 847, 862, 877, 352, 365]
private theorem ok329 : cycleOK c329 = true := by decide
private def c330 : List Nat := [207, 222, 1797, 1770, 1375, 1360, 1615, 1600, 1585, 1566, 1551, 1716, 1701, 336, 352, 365]
private theorem ok330 : cycleOK c330 = true := by decide
private def c331 : List Nat := [336, 352, 877, 862, 847, 832, 816, 1071, 1086, 1345, 1360, 1615, 1600, 1585, 1566, 1551, 1716, 1701]
private theorem ok331 : cycleOK c331 = true := by decide
private theorem cover331 : c331.toFinset ⊆ c329.toFinset ∪ c330.toFinset := by decide
private def c332 : List Nat := [99, 118, 130, 1225, 1240, 832, 816, 1071, 1086, 1345, 1360, 1375, 1770, 1797, 1807, 1816]
private theorem ok332 : cycleOK c332 = true := by decide
private def c333 : List Nat := [99, 118, 313, 298, 703, 718, 728, 1585, 1600, 1615, 1360, 1375, 1770, 1797, 1807, 1816]
private theorem ok333 : cycleOK c333 = true := by decide
private def c334 : List Nat := [118, 130, 1225, 1240, 832, 816, 1071, 1086, 1345, 1360, 1615, 1600, 1585, 728, 718, 703, 298, 313]
private theorem ok334 : cycleOK c334 = true := by decide
private theorem cover334 : c334.toFinset ⊆ c332.toFinset ∪ c333.toFinset := by decide
private def c335 : List Nat := [118, 130, 1225, 1240, 832, 847, 862, 877, 352, 336, 1701, 1716, 1551, 1566, 1585, 728, 718, 703, 298, 313]
private theorem ok335 : cycleOK c335 = true := by decide
private theorem cover335 : c335.toFinset ⊆ c331.toFinset ∪ c334.toFinset := by decide
private def c336 : List Nat := [130, 141, 156, 171, 188, 198, 213, 1788, 1776, 1761, 1746, 1731, 1716, 1701, 336, 352, 877, 862, 847, 832, 1240, 1225]
private theorem ok336 : cycleOK c336 = true := by decide
private theorem cover336 : c336.toFinset ⊆ c233.toFinset ∪ c335.toFinset := by decide
private def c337 : List Nat := [36, 51, 1056, 1041, 1026, 1014, 999, 984, 973, 958, 943, 141, 130, 1225, 1240, 832, 847, 862, 877, 352, 336, 1701, 1716, 1731]
private theorem ok337 : cycleOK c337 = true := by decide
private theorem cover337 : c337.toFinset ⊆ c328.toFinset ∪ c336.toFinset := by decide
private def c338 : List Nat := [130, 141, 156, 171, 487, 506, 1530, 1517, 1832, 1847, 992, 977, 966, 951, 1746, 1731, 1716, 1701, 336, 352, 877, 862, 847, 832, 1240, 1225]
private theorem ok338 : cycleOK c338 = true := by decide
private theorem cover338 : c338.toFinset ⊆ c324.toFinset ∪ c337.toFinset := by decide
private def c339 : List Nat := [224, 239, 1274, 1259, 1560, 1579, 722, 737, 902, 892, 1411, 1403, 1380, 1377, 1772, 1799]
private theorem ok339 : cycleOK c339 = true := by decide
private def c340 : List Nat := [224, 239, 1274, 1289, 1294, 1309, 454, 469, 484, 503, 518, 1403, 1380, 1377, 1772, 1799]
private theorem ok340 : cycleOK c340 = true := by decide
private def c341 : List Nat := [454, 469, 484, 503, 518, 1403, 1411, 892, 902, 737, 722, 1579, 1560, 1259, 1274, 1289, 1294, 1309]
private theorem ok341 : cycleOK c341 = true := by decide
private theorem cover341 : c341.toFinset ⊆ c339.toFinset ∪ c340.toFinset := by decide
private def c342 : List Nat := [454, 469, 484, 503, 518, 1403, 1411, 892, 902, 918, 939, 954, 969, 980, 1294, 1309]
private theorem ok342 : cycleOK c342 = true := by decide
private def c343 : List Nat := [61, 76, 91, 110, 305, 320, 1324, 1309, 454, 469, 484, 503, 518, 1403, 1411, 1426]
private theorem ok343 : cycleOK c343 = true := by decide
private def c344 : List Nat := [61, 76, 91, 110, 305, 320, 1324, 1309, 1294, 980, 969, 954, 939, 918, 902, 892, 1411, 1426]
private theorem ok344 : cycleOK c344 = true := by decide
private theorem cover344 : c344.toFinset ⊆ c342.toFinset ∪ c343.toFinset := by decide
private def c345 : List Nat := [61, 76, 91, 110, 305, 320, 1324, 1309, 1294, 1289, 1274, 1259, 1560, 1579, 722, 737, 902, 892, 1411, 1426]
private theorem ok345 : cycleOK c345 = true := by decide
private theorem cover345 : c345.toFinset ⊆ c341.toFinset ∪ c344.toFinset := by decide
private def c346 : List Nat := [10, 265, 250, 1135, 1150, 1165, 1686, 1701, 1716, 1551, 1566, 1585, 1600, 1615, 1630, 1885]
private theorem ok346 : cycleOK c346 = true := by decide
private def c347 : List Nat := [10, 265, 250, 1135, 1150, 625, 634, 469, 454, 1309, 1324, 1345, 1360, 1615, 1630, 1885]
private theorem ok347 : cycleOK c347 = true := by decide
private def c348 : List Nat := [454, 469, 634, 625, 1150, 1165, 1686, 1701, 1716, 1551, 1566, 1585, 1600, 1615, 1360, 1345, 1324, 1309]
private theorem ok348 : cycleOK c348 = true := by decide
private theorem cover348 : c348.toFinset ⊆ c346.toFinset ∪ c347.toFinset := by decide
private def c349 : List Nat := [336, 352, 877, 862, 847, 832, 816, 1071, 1086, 1345, 1324, 1309, 454, 469, 634, 625, 1150, 1165, 1686, 1701]
private theorem ok349 : cycleOK c349 = true := by decide
private theorem cover349 : c349.toFinset ⊆ c331.toFinset ∪ c348.toFinset := by decide
private def c350 : List Nat := [336, 352, 877, 892, 902, 737, 722, 1579, 1560, 1259, 1274, 1289, 1294, 1309, 454, 469, 634, 625, 1150, 1165, 1686, 1701]
private theorem ok350 : cycleOK c350 = true := by decide
private theorem cover350 : c350.toFinset ⊆ c345.toFinset ∪ c349.toFinset := by decide
private def c351 : List Nat := [682, 697, 712, 722, 1579, 1560, 1259, 1243, 835, 819, 808, 780, 1666, 1651, 1456, 1484]
private theorem ok351 : cycleOK c351 = true := by decide
private def c352 : List Nat := [336, 352, 877, 892, 902, 737, 722, 712, 697, 682, 1484, 1456, 1651, 1666, 1686, 1701]
private theorem ok352 : cycleOK c352 = true := by decide
private def c353 : List Nat := [336, 352, 877, 892, 902, 737, 722, 1579, 1560, 1259, 1243, 835, 819, 808, 780, 1666, 1686, 1701]
private theorem ok353 : cycleOK c353 = true := by decide
private theorem cover353 : c353.toFinset ⊆ c351.toFinset ∪ c352.toFinset := by decide
private def c354 : List Nat := [77, 92, 1824, 1800, 765, 780, 808, 819, 835, 1243, 1259, 1560, 1579, 1594, 589, 602]
private theorem ok354 : cycleOK c354 = true := by decide
private def c355 : List Nat := [77, 92, 1824, 1800, 765, 780, 1666, 1651, 1456, 1484, 682, 697, 712, 722, 1579, 1594, 589, 602]
private theorem ok355 : cycleOK c355 = true := by decide
private theorem cover355 : c355.toFinset ⊆ c351.toFinset ∪ c354.toFinset := by decide
private def c356 : List Nat := [77, 92, 1824, 1800, 765, 780, 1666, 1686, 1701, 336, 352, 877, 892, 902, 737, 722, 1579, 1594, 589, 602]
private theorem ok356 : cycleOK c356 = true := by decide
private theorem cover356 : c356.toFinset ⊆ c353.toFinset ∪ c355.toFinset := by decide
private def c357 : List Nat := [15, 30, 1725, 1710, 1545, 1560, 1259, 1243, 835, 819, 808, 780, 765, 750, 435, 420]
private theorem ok357 : cycleOK c357 = true := by decide
private def c358 : List Nat := [15, 30, 1725, 1710, 1545, 1560, 1579, 1594, 589, 602, 77, 92, 1824, 1800, 765, 750, 435, 420]
private theorem ok358 : cycleOK c358 = true := by decide
private theorem cover358 : c358.toFinset ⊆ c354.toFinset ∪ c357.toFinset := by decide
private def c359 : List Nat := [15, 30, 1725, 1710, 1545, 1560, 1579, 722, 712, 697, 682, 1484, 1456, 1651, 1666, 780, 765, 750, 435, 420]
private theorem ok359 : cycleOK c359 = true := by decide
private theorem cover359 : c359.toFinset ⊆ c355.toFinset ∪ c358.toFinset := by decide
private def c360 : List Nat := [15, 30, 1725, 1710, 1545, 1560, 1579, 722, 737, 902, 892, 877, 352, 336, 1701, 1686, 1666, 780, 765, 750, 435, 420]
private theorem ok360 : cycleOK c360 = true := by decide
private theorem cover360 : c360.toFinset ⊆ c356.toFinset ∪ c359.toFinset := by decide
private def c361 : List Nat := [15, 30, 1725, 1710, 1545, 1560, 1259, 1274, 1289, 1294, 1309, 454, 469, 634, 625, 1150, 1165, 1686, 1666, 780, 765, 750, 435, 420]
private theorem ok361 : cycleOK c361 = true := by decide
private theorem cover361 : c361.toFinset ⊆ c350.toFinset ∪ c360.toFinset := by decide
private def c362 : List Nat := [188, 198, 213, 1788, 1776, 1761, 1746, 1731, 1716, 1701, 1686, 1165, 1171, 1016, 1028, 1043]
private theorem ok362 : cycleOK c362 = true := by decide
private def c363 : List Nat := [188, 198, 213, 1788, 1776, 1366, 1351, 1336, 1330, 1315, 1300, 986, 1001, 1016, 1028, 1043]
private theorem ok363 : cycleOK c363 = true := by decide
private def c364 : List Nat := [986, 1001, 1016, 1171, 1165, 1686, 1701, 1716, 1731, 1746, 1761, 1776, 1366, 1351, 1336, 1330, 1315, 1300]
private theorem ok364 : cycleOK c364 = true := by decide
private theorem cover364 : c364.toFinset ⊆ c362.toFinset ∪ c363.toFinset := by decide
private def c365 : List Nat := [141, 156, 171, 188, 1043, 1028, 1016, 1001, 1856, 1871, 866, 881, 896, 906, 922, 943]
private theorem ok365 : cycleOK c365 = true := by decide
private def c366 : List Nat := [188, 198, 213, 1788, 1776, 1366, 1384, 1407, 1415, 896, 881, 866, 1871, 1856, 1001, 1016, 1028, 1043]
private theorem ok366 : cycleOK c366 = true := by decide
private theorem cover366 : c366.toFinset ⊆ c320.toFinset ∪ c365.toFinset := by decide
private def c367 : List Nat := [866, 881, 896, 1415, 1407, 1384, 1366, 1776, 1761, 1746, 1731, 1716, 1701, 1686, 1165, 1171, 1016, 1001, 1856, 1871]
private theorem ok367 : cycleOK c367 = true := by decide
private theorem cover367 : c367.toFinset ⊆ c364.toFinset ∪ c366.toFinset := by decide
private def c368 : List Nat := [90, 109, 121, 1216, 1201, 1186, 1171, 1016, 1028, 1043, 188, 198, 213, 1788, 1813, 1822]
private theorem ok368 : cycleOK c368 = true := by decide
private def c369 : List Nat := [90, 109, 121, 1216, 1201, 1186, 1171, 1165, 1686, 1701, 1716, 1731, 1746, 1761, 1776, 1788, 1813, 1822]
private theorem ok369 : cycleOK c369 = true := by decide
private theorem cover369 : c369.toFinset ⊆ c362.toFinset ∪ c368.toFinset := by decide
private def c370 : List Nat := [685, 700, 715, 725, 1582, 1563, 1247, 1231, 838, 822, 796, 783, 1669, 1654, 1459, 1472]
private theorem ok370 : cycleOK c370 = true := by decide
private def c371 : List Nat := [666, 685, 1472, 1459, 1654, 1669, 783, 796, 822, 1077, 1092, 1336, 1351, 1366, 1776, 1761]
private theorem ok371 : cycleOK c371 = true := by decide
private def c372 : List Nat := [666, 685, 700, 715, 725, 1582, 1563, 1247, 1231, 838, 822, 1077, 1092, 1336, 1351, 1366, 1776, 1761]
private theorem ok372 : cycleOK c372 = true := by decide
private theorem cover372 : c372.toFinset ⊆ c370.toFinset ∪ c371.toFinset := by decide
private def c373 : List Nat := [822, 838, 1231, 1216, 1201, 1186, 1171, 1165, 1686, 1701, 1716, 1731, 1746, 1761, 1776, 1366, 1351, 1336, 1092, 1077]
private theorem ok373 : cycleOK c373 = true := by decide
private theorem cover373 : c373.toFinset ⊆ c369.toFinset ∪ c372.toFinset := by decide
private def c374 : List Nat := [822, 838, 1231, 1216, 1201, 1186, 1171, 1016, 1001, 1856, 1871, 866, 881, 896, 1415, 1407, 1384, 1366, 1351, 1336, 1092, 1077]
private theorem ok374 : cycleOK c374 = true := by decide
private theorem cover374 : c374.toFinset ⊆ c367.toFinset ∪ c373.toFinset := by decide
private def c375 : List Nat := [171, 188, 1043, 1028, 1016, 1001, 986, 1300, 1315, 1330, 1336, 1092, 1105, 1505, 1517, 1530, 506, 487]
private theorem ok375 : cycleOK c375 = true := by decide
private theorem cover375 : c375.toFinset ⊆ c363.toFinset ∪ c313.toFinset := by decide
private def c376 : List Nat := [171, 188, 1043, 1028, 1016, 1001, 986, 960, 945, 1740, 1725, 1710, 1545, 1530, 506, 487]
private theorem ok376 : cycleOK c376 = true := by decide
private def c377 : List Nat := [11, 266, 281, 536, 521, 506, 487, 171, 188, 1043, 1028, 1016, 1001, 1856, 1871, 1886]
private theorem ok377 : cycleOK c377 = true := by decide
private def c378 : List Nat := [11, 266, 281, 536, 521, 506, 1530, 1545, 1710, 1725, 1740, 945, 960, 986, 1001, 1856, 1871, 1886]
private theorem ok378 : cycleOK c378 = true := by decide
private theorem cover378 : c378.toFinset ⊆ c376.toFinset ∪ c377.toFinset := by decide
private def c379 : List Nat := [11, 266, 281, 536, 521, 506, 1530, 1517, 1505, 1105, 1092, 1336, 1330, 1315, 1300, 986, 1001, 1856, 1871, 1886]
private theorem ok379 : cycleOK c379 = true := by decide
private theorem cover379 : c379.toFinset ⊆ c375.toFinset ∪ c378.toFinset := by decide
private def c380 : List Nat := [666, 685, 1472, 1487, 1502, 1529, 1542, 1557, 1572, 1576, 1591, 1606, 1351, 1366, 1776, 1761]
private theorem ok380 : cycleOK c380 = true := by decide
private def c381 : List Nat := [666, 685, 1472, 1487, 1502, 1102, 1117, 922, 906, 896, 1415, 1407, 1384, 1366, 1776, 1761]
private theorem ok381 : cycleOK c381 = true := by decide
private def c382 : List Nat := [896, 906, 922, 1117, 1102, 1502, 1529, 1542, 1557, 1572, 1576, 1591, 1606, 1351, 1366, 1384, 1407, 1415]
private theorem ok382 : cycleOK c382 = true := by decide
private theorem cover382 : c382.toFinset ⊆ c380.toFinset ∪ c381.toFinset := by decide
private def c383 : List Nat := [130, 141, 943, 922, 906, 741, 756, 771, 1806, 1796, 221, 236, 1271, 1256, 1240, 1225]
private theorem ok383 : cycleOK c383 = true := by decide
private def c384 : List Nat := [11, 266, 251, 236, 221, 1796, 1806, 771, 756, 741, 906, 896, 881, 866, 1871, 1886]
private theorem ok384 : cycleOK c384 = true := by decide
private def c385 : List Nat := [11, 266, 251, 236, 1271, 1256, 1240, 1225, 130, 141, 943, 922, 906, 896, 881, 866, 1871, 1886]
private theorem ok385 : cycleOK c385 = true := by decide
private theorem cover385 : c385.toFinset ⊆ c383.toFinset ∪ c384.toFinset := by decide
private def c386 : List Nat := [11, 266, 251, 236, 1271, 1256, 1572, 1576, 1591, 1606, 1351, 1366, 1384, 1407, 1415, 896, 881, 866, 1871, 1886]
private theorem ok386 : cycleOK c386 = true := by decide
private theorem cover386 : c386.toFinset ⊆ c382.toFinset ∪ c385.toFinset := by decide
private def c387 : List Nat := [11, 266, 281, 536, 521, 506, 1530, 1517, 1505, 1105, 1092, 1336, 1351, 1366, 1384, 1407, 1415, 896, 881, 866, 1871, 1886]
private theorem ok387 : cycleOK c387 = true := by decide
private theorem cover387 : c387.toFinset ⊆ c379.toFinset ∪ c386.toFinset := by decide
private def c388 : List Nat := [11, 266, 281, 536, 521, 506, 1530, 1517, 1505, 1105, 1092, 1077, 822, 838, 1231, 1216, 1201, 1186, 1171, 1016, 1001, 1856, 1871, 1886]
private theorem ok388 : cycleOK c388 = true := by decide
private theorem cover388 : c388.toFinset ⊆ c374.toFinset ∪ c387.toFinset := by decide
private def c389 : List Nat := [11, 266, 281, 536, 521, 506, 1530, 1545, 1710, 1725, 30, 15, 420, 435, 750, 765, 780, 1666, 1686, 1165, 1171, 1016, 1001, 1856, 1871, 1886]
private theorem ok389 : cycleOK c389 = true := by decide
private theorem cover389 : c389.toFinset ⊆ c361.toFinset ∪ c388.toFinset := by decide
private def c390 : List Nat := [15, 30, 1725, 1710, 1545, 1530, 506, 487, 171, 156, 141, 130, 1225, 1240, 832, 847, 862, 877, 352, 336, 1701, 1686, 1666, 780, 765, 750, 435, 420]
private theorem ok390 : cycleOK c390 = true := by decide
private theorem cover390 : c390.toFinset ⊆ c338.toFinset ∪ c389.toFinset := by decide
private def c391 : List Nat := [30, 45, 60, 75, 90, 1822, 1837, 1522, 1510, 1095, 1110, 1125, 1140, 615, 639, 652, 847, 832, 1240, 1225, 130, 141, 156, 171, 487, 506, 1530, 1545, 1710, 1725]
private theorem ok391 : cycleOK c391 = true := by decide
private theorem cover391 : c391.toFinset ⊆ c308.toFinset ∪ c390.toFinset := by decide
private def c392 : List Nat := [30, 45, 60, 75, 90, 1822, 1813, 778, 793, 806, 817, 1072, 1057, 1042, 187, 197, 370, 385, 400, 415, 1210, 1225, 130, 141, 156, 171, 487, 506, 1530, 1545, 1710, 1725]
private theorem ok392 : cycleOK c392 = true := by decide
private theorem cover392 : c392.toFinset ⊆ c194.toFinset ∪ c391.toFinset := by decide

theorem coreWindow (marked : Finset Nat) : HasWindow marked := by
  by_contra h
  have h0 : Low marked c0 := leaf h ok0 (by decide)
  have h1 : Low marked c1 := leaf h ok1 (by decide)
  have h2 : Low marked c2 := combine h ok2 (by decide) cover2 h0 h1
  have h3 : Low marked c3 := leaf h ok3 (by decide)
  have h4 : Low marked c4 := leaf h ok4 (by decide)
  have h5 : Low marked c5 := combine h ok5 (by decide) cover5 h3 h4
  have h6 : Low marked c6 := combine h ok6 (by decide) cover6 h2 h5
  have h7 : Low marked c7 := leaf h ok7 (by decide)
  have h8 : Low marked c8 := leaf h ok8 (by decide)
  have h9 : Low marked c9 := combine h ok9 (by decide) cover9 h7 h8
  have h10 : Low marked c10 := leaf h ok10 (by decide)
  have h11 : Low marked c11 := leaf h ok11 (by decide)
  have h12 : Low marked c12 := combine h ok12 (by decide) cover12 h10 h11
  have h13 : Low marked c13 := combine h ok13 (by decide) cover13 h9 h12
  have h14 : Low marked c14 := combine h ok14 (by decide) cover14 h6 h13
  have h15 : Low marked c15 := leaf h ok15 (by decide)
  have h16 : Low marked c16 := leaf h ok16 (by decide)
  have h17 : Low marked c17 := combine h ok17 (by decide) cover17 h15 h16
  have h18 : Low marked c18 := leaf h ok18 (by decide)
  have h19 : Low marked c19 := combine h ok19 (by decide) cover19 h16 h18
  have h20 : Low marked c20 := combine h ok20 (by decide) cover20 h17 h19
  have h21 : Low marked c21 := leaf h ok21 (by decide)
  have h22 : Low marked c22 := leaf h ok22 (by decide)
  have h23 : Low marked c23 := combine h ok23 (by decide) cover23 h21 h22
  have h24 : Low marked c24 := leaf h ok24 (by decide)
  have h25 : Low marked c25 := leaf h ok25 (by decide)
  have h26 : Low marked c26 := combine h ok26 (by decide) cover26 h24 h25
  have h27 : Low marked c27 := combine h ok27 (by decide) cover27 h23 h26
  have h28 : Low marked c28 := combine h ok28 (by decide) cover28 h20 h27
  have h29 : Low marked c29 := combine h ok29 (by decide) cover29 h14 h28
  have h30 : Low marked c30 := leaf h ok30 (by decide)
  have h31 : Low marked c31 := leaf h ok31 (by decide)
  have h32 : Low marked c32 := combine h ok32 (by decide) cover32 h30 h31
  have h33 : Low marked c33 := leaf h ok33 (by decide)
  have h34 : Low marked c34 := combine h ok34 (by decide) cover34 h31 h33
  have h35 : Low marked c35 := combine h ok35 (by decide) cover35 h32 h34
  have h36 : Low marked c36 := leaf h ok36 (by decide)
  have h37 : Low marked c37 := leaf h ok37 (by decide)
  have h38 : Low marked c38 := combine h ok38 (by decide) cover38 h36 h37
  have h39 : Low marked c39 := leaf h ok39 (by decide)
  have h40 : Low marked c40 := leaf h ok40 (by decide)
  have h41 : Low marked c41 := combine h ok41 (by decide) cover41 h39 h40
  have h42 : Low marked c42 := combine h ok42 (by decide) cover42 h38 h41
  have h43 : Low marked c43 := combine h ok43 (by decide) cover43 h35 h42
  have h44 : Low marked c44 := leaf h ok44 (by decide)
  have h45 : Low marked c45 := leaf h ok45 (by decide)
  have h46 : Low marked c46 := combine h ok46 (by decide) cover46 h44 h45
  have h47 : Low marked c47 := leaf h ok47 (by decide)
  have h48 : Low marked c48 := combine h ok48 (by decide) cover48 h45 h47
  have h49 : Low marked c49 := combine h ok49 (by decide) cover49 h46 h48
  have h50 : Low marked c50 := leaf h ok50 (by decide)
  have h51 : Low marked c51 := combine h ok51 (by decide) cover51 h50 h30
  have h52 : Low marked c52 := leaf h ok52 (by decide)
  have h53 : Low marked c53 := leaf h ok53 (by decide)
  have h54 : Low marked c54 := combine h ok54 (by decide) cover54 h52 h53
  have h55 : Low marked c55 := combine h ok55 (by decide) cover55 h51 h54
  have h56 : Low marked c56 := combine h ok56 (by decide) cover56 h49 h55
  have h57 : Low marked c57 := combine h ok57 (by decide) cover57 h43 h56
  have h58 : Low marked c58 := combine h ok58 (by decide) cover58 h29 h57
  have h59 : Low marked c59 := leaf h ok59 (by decide)
  have h60 : Low marked c60 := leaf h ok60 (by decide)
  have h61 : Low marked c61 := combine h ok61 (by decide) cover61 h59 h60
  have h62 : Low marked c62 := leaf h ok62 (by decide)
  have h63 : Low marked c63 := leaf h ok63 (by decide)
  have h64 : Low marked c64 := combine h ok64 (by decide) cover64 h62 h63
  have h65 : Low marked c65 := combine h ok65 (by decide) cover65 h61 h64
  have h66 : Low marked c66 := leaf h ok66 (by decide)
  have h67 : Low marked c67 := combine h ok67 (by decide) cover67 h60 h66
  have h68 : Low marked c68 := combine h ok68 (by decide) cover68 h61 h67
  have h69 : Low marked c69 := combine h ok69 (by decide) cover69 h65 h68
  have h70 : Low marked c70 := leaf h ok70 (by decide)
  have h71 : Low marked c71 := leaf h ok71 (by decide)
  have h72 : Low marked c72 := combine h ok72 (by decide) cover72 h70 h71
  have h73 : Low marked c73 := leaf h ok73 (by decide)
  have h74 : Low marked c74 := combine h ok74 (by decide) cover74 h73 h71
  have h75 : Low marked c75 := combine h ok75 (by decide) cover75 h72 h74
  have h76 : Low marked c76 := leaf h ok76 (by decide)
  have h77 : Low marked c77 := leaf h ok77 (by decide)
  have h78 : Low marked c78 := combine h ok78 (by decide) cover78 h76 h77
  have h79 : Low marked c79 := leaf h ok79 (by decide)
  have h80 : Low marked c80 := combine h ok80 (by decide) cover80 h76 h79
  have h81 : Low marked c81 := combine h ok81 (by decide) cover81 h78 h80
  have h82 : Low marked c82 := combine h ok82 (by decide) cover82 h75 h81
  have h83 : Low marked c83 := combine h ok83 (by decide) cover83 h69 h82
  have h84 : Low marked c84 := leaf h ok84 (by decide)
  have h85 : Low marked c85 := leaf h ok85 (by decide)
  have h86 : Low marked c86 := combine h ok86 (by decide) cover86 h84 h85
  have h87 : Low marked c87 := leaf h ok87 (by decide)
  have h88 : Low marked c88 := leaf h ok88 (by decide)
  have h89 : Low marked c89 := combine h ok89 (by decide) cover89 h87 h88
  have h90 : Low marked c90 := combine h ok90 (by decide) cover90 h86 h89
  have h91 : Low marked c91 := leaf h ok91 (by decide)
  have h92 : Low marked c92 := leaf h ok92 (by decide)
  have h93 : Low marked c93 := combine h ok93 (by decide) cover93 h91 h92
  have h94 : Low marked c94 := leaf h ok94 (by decide)
  have h95 : Low marked c95 := leaf h ok95 (by decide)
  have h96 : Low marked c96 := combine h ok96 (by decide) cover96 h94 h95
  have h97 : Low marked c97 := combine h ok97 (by decide) cover97 h93 h96
  have h98 : Low marked c98 := combine h ok98 (by decide) cover98 h90 h97
  have h99 : Low marked c99 := leaf h ok99 (by decide)
  have h100 : Low marked c100 := leaf h ok100 (by decide)
  have h101 : Low marked c101 := combine h ok101 (by decide) cover101 h99 h100
  have h102 : Low marked c102 := leaf h ok102 (by decide)
  have h103 : Low marked c103 := leaf h ok103 (by decide)
  have h104 : Low marked c104 := combine h ok104 (by decide) cover104 h102 h103
  have h105 : Low marked c105 := combine h ok105 (by decide) cover105 h101 h104
  have h106 : Low marked c106 := leaf h ok106 (by decide)
  have h107 : Low marked c107 := leaf h ok107 (by decide)
  have h108 : Low marked c108 := combine h ok108 (by decide) cover108 h106 h107
  have h109 : Low marked c109 := leaf h ok109 (by decide)
  have h110 : Low marked c110 := combine h ok110 (by decide) cover110 h107 h109
  have h111 : Low marked c111 := combine h ok111 (by decide) cover111 h108 h110
  have h112 : Low marked c112 := combine h ok112 (by decide) cover112 h105 h111
  have h113 : Low marked c113 := combine h ok113 (by decide) cover113 h98 h112
  have h114 : Low marked c114 := combine h ok114 (by decide) cover114 h83 h113
  have h115 : Low marked c115 := combine h ok115 (by decide) cover115 h58 h114
  have h116 : Low marked c116 := leaf h ok116 (by decide)
  have h117 : Low marked c117 := leaf h ok117 (by decide)
  have h118 : Low marked c118 := combine h ok118 (by decide) cover118 h116 h117
  have h119 : Low marked c119 := leaf h ok119 (by decide)
  have h120 : Low marked c120 := leaf h ok120 (by decide)
  have h121 : Low marked c121 := combine h ok121 (by decide) cover121 h119 h120
  have h122 : Low marked c122 := combine h ok122 (by decide) cover122 h118 h121
  have h123 : Low marked c123 := combine h ok123 (by decide) cover123 h35 h122
  have h124 : Low marked c124 := leaf h ok124 (by decide)
  have h125 : Low marked c125 := combine h ok125 (by decide) cover125 h124 h60
  have h126 : Low marked c126 := leaf h ok126 (by decide)
  have h127 : Low marked c127 := leaf h ok127 (by decide)
  have h128 : Low marked c128 := combine h ok128 (by decide) cover128 h126 h127
  have h129 : Low marked c129 := combine h ok129 (by decide) cover129 h125 h128
  have h130 : Low marked c130 := leaf h ok130 (by decide)
  have h131 : Low marked c131 := combine h ok131 (by decide) cover131 h0 h130
  have h132 : Low marked c132 := leaf h ok132 (by decide)
  have h133 : Low marked c133 := leaf h ok133 (by decide)
  have h134 : Low marked c134 := combine h ok134 (by decide) cover134 h132 h133
  have h135 : Low marked c135 := combine h ok135 (by decide) cover135 h131 h134
  have h136 : Low marked c136 := combine h ok136 (by decide) cover136 h129 h135
  have h137 : Low marked c137 := combine h ok137 (by decide) cover137 h123 h136
  have h138 : Low marked c138 := leaf h ok138 (by decide)
  have h139 : Low marked c139 := leaf h ok139 (by decide)
  have h140 : Low marked c140 := combine h ok140 (by decide) cover140 h138 h139
  have h141 : Low marked c141 := leaf h ok141 (by decide)
  have h142 : Low marked c142 := combine h ok142 (by decide) cover142 h138 h141
  have h143 : Low marked c143 := combine h ok143 (by decide) cover143 h140 h142
  have h144 : Low marked c144 := combine h ok144 (by decide) cover144 h41 h64
  have h145 : Low marked c145 := combine h ok145 (by decide) cover145 h143 h144
  have h146 : Low marked c146 := combine h ok146 (by decide) cover146 h145 h14
  have h147 : Low marked c147 := combine h ok147 (by decide) cover147 h137 h146
  have h148 : Low marked c148 := leaf h ok148 (by decide)
  have h149 : Low marked c149 := leaf h ok149 (by decide)
  have h150 : Low marked c150 := combine h ok150 (by decide) cover150 h148 h149
  have h151 : Low marked c151 := leaf h ok151 (by decide)
  have h152 : Low marked c152 := leaf h ok152 (by decide)
  have h153 : Low marked c153 := combine h ok153 (by decide) cover153 h151 h152
  have h154 : Low marked c154 := combine h ok154 (by decide) cover154 h150 h153
  have h155 : Low marked c155 := leaf h ok155 (by decide)
  have h156 : Low marked c156 := leaf h ok156 (by decide)
  have h157 : Low marked c157 := combine h ok157 (by decide) cover157 h155 h156
  have h158 : Low marked c158 := leaf h ok158 (by decide)
  have h159 : Low marked c159 := leaf h ok159 (by decide)
  have h160 : Low marked c160 := combine h ok160 (by decide) cover160 h158 h159
  have h161 : Low marked c161 := combine h ok161 (by decide) cover161 h157 h160
  have h162 : Low marked c162 := combine h ok162 (by decide) cover162 h154 h161
  have h163 : Low marked c163 := leaf h ok163 (by decide)
  have h164 : Low marked c164 := leaf h ok164 (by decide)
  have h165 : Low marked c165 := combine h ok165 (by decide) cover165 h163 h164
  have h166 : Low marked c166 := leaf h ok166 (by decide)
  have h167 : Low marked c167 := combine h ok167 (by decide) cover167 h164 h166
  have h168 : Low marked c168 := combine h ok168 (by decide) cover168 h165 h167
  have h169 : Low marked c169 := leaf h ok169 (by decide)
  have h170 : Low marked c170 := leaf h ok170 (by decide)
  have h171 : Low marked c171 := combine h ok171 (by decide) cover171 h169 h170
  have h172 : Low marked c172 := leaf h ok172 (by decide)
  have h173 : Low marked c173 := leaf h ok173 (by decide)
  have h174 : Low marked c174 := combine h ok174 (by decide) cover174 h172 h173
  have h175 : Low marked c175 := combine h ok175 (by decide) cover175 h171 h174
  have h176 : Low marked c176 := combine h ok176 (by decide) cover176 h168 h175
  have h177 : Low marked c177 := combine h ok177 (by decide) cover177 h162 h176
  have h178 : Low marked c178 := leaf h ok178 (by decide)
  have h179 : Low marked c179 := leaf h ok179 (by decide)
  have h180 : Low marked c180 := combine h ok180 (by decide) cover180 h178 h179
  have h181 : Low marked c181 := combine h ok181 (by decide) cover181 h180 h165
  have h182 : Low marked c182 := combine h ok182 (by decide) cover182 h181 h168
  have h183 : Low marked c183 := leaf h ok183 (by decide)
  have h184 : Low marked c184 := leaf h ok184 (by decide)
  have h185 : Low marked c185 := combine h ok185 (by decide) cover185 h183 h184
  have h186 : Low marked c186 := combine h ok186 (by decide) cover186 h185 h165
  have h187 : Low marked c187 := leaf h ok187 (by decide)
  have h188 : Low marked c188 := combine h ok188 (by decide) cover188 h163 h187
  have h189 : Low marked c189 := combine h ok189 (by decide) cover189 h185 h188
  have h190 : Low marked c190 := combine h ok190 (by decide) cover190 h186 h189
  have h191 : Low marked c191 := combine h ok191 (by decide) cover191 h182 h190
  have h192 : Low marked c192 := combine h ok192 (by decide) cover192 h177 h191
  have h193 : Low marked c193 := combine h ok193 (by decide) cover193 h147 h192
  have h194 : Low marked c194 := combine h ok194 (by decide) cover194 h115 h193
  have h195 : Low marked c195 := leaf h ok195 (by decide)
  have h196 : Low marked c196 := leaf h ok196 (by decide)
  have h197 : Low marked c197 := combine h ok197 (by decide) cover197 h195 h196
  have h198 : Low marked c198 := leaf h ok198 (by decide)
  have h199 : Low marked c199 := leaf h ok199 (by decide)
  have h200 : Low marked c200 := combine h ok200 (by decide) cover200 h198 h199
  have h201 : Low marked c201 := combine h ok201 (by decide) cover201 h197 h200
  have h202 : Low marked c202 := leaf h ok202 (by decide)
  have h203 : Low marked c203 := leaf h ok203 (by decide)
  have h204 : Low marked c204 := combine h ok204 (by decide) cover204 h202 h203
  have h205 : Low marked c205 := leaf h ok205 (by decide)
  have h206 : Low marked c206 := combine h ok206 (by decide) cover206 h10 h205
  have h207 : Low marked c207 := combine h ok207 (by decide) cover207 h204 h206
  have h208 : Low marked c208 := combine h ok208 (by decide) cover208 h201 h207
  have h209 : Low marked c209 := leaf h ok209 (by decide)
  have h210 : Low marked c210 := leaf h ok210 (by decide)
  have h211 : Low marked c211 := combine h ok211 (by decide) cover211 h209 h210
  have h212 : Low marked c212 := leaf h ok212 (by decide)
  have h213 : Low marked c213 := combine h ok213 (by decide) cover213 h212 h210
  have h214 : Low marked c214 := combine h ok214 (by decide) cover214 h211 h213
  have h215 : Low marked c215 := leaf h ok215 (by decide)
  have h216 : Low marked c216 := leaf h ok216 (by decide)
  have h217 : Low marked c217 := combine h ok217 (by decide) cover217 h215 h216
  have h218 : Low marked c218 := combine h ok218 (by decide) cover218 h217 h213
  have h219 : Low marked c219 := combine h ok219 (by decide) cover219 h214 h218
  have h220 : Low marked c220 := combine h ok220 (by decide) cover220 h208 h219
  have h221 : Low marked c221 := leaf h ok221 (by decide)
  have h222 : Low marked c222 := leaf h ok222 (by decide)
  have h223 : Low marked c223 := combine h ok223 (by decide) cover223 h221 h222
  have h224 : Low marked c224 := leaf h ok224 (by decide)
  have h225 : Low marked c225 := leaf h ok225 (by decide)
  have h226 : Low marked c226 := combine h ok226 (by decide) cover226 h224 h225
  have h227 : Low marked c227 := combine h ok227 (by decide) cover227 h223 h226
  have h228 : Low marked c228 := leaf h ok228 (by decide)
  have h229 : Low marked c229 := leaf h ok229 (by decide)
  have h230 : Low marked c230 := combine h ok230 (by decide) cover230 h228 h229
  have h231 : Low marked c231 := leaf h ok231 (by decide)
  have h232 : Low marked c232 := combine h ok232 (by decide) cover232 h228 h231
  have h233 : Low marked c233 := combine h ok233 (by decide) cover233 h230 h232
  have h234 : Low marked c234 := combine h ok234 (by decide) cover234 h227 h233
  have h235 : Low marked c235 := leaf h ok235 (by decide)
  have h236 : Low marked c236 := leaf h ok236 (by decide)
  have h237 : Low marked c237 := combine h ok237 (by decide) cover237 h235 h236
  have h238 : Low marked c238 := leaf h ok238 (by decide)
  have h239 : Low marked c239 := leaf h ok239 (by decide)
  have h240 : Low marked c240 := combine h ok240 (by decide) cover240 h238 h239
  have h241 : Low marked c241 := combine h ok241 (by decide) cover241 h237 h240
  have h242 : Low marked c242 := leaf h ok242 (by decide)
  have h243 : Low marked c243 := combine h ok243 (by decide) cover243 h242 h209
  have h244 : Low marked c244 := leaf h ok244 (by decide)
  have h245 : Low marked c245 := combine h ok245 (by decide) cover245 h231 h244
  have h246 : Low marked c246 := combine h ok246 (by decide) cover246 h243 h245
  have h247 : Low marked c247 := combine h ok247 (by decide) cover247 h241 h246
  have h248 : Low marked c248 := combine h ok248 (by decide) cover248 h234 h247
  have h249 : Low marked c249 := combine h ok249 (by decide) cover249 h220 h248
  have h250 : Low marked c250 := leaf h ok250 (by decide)
  have h251 : Low marked c251 := leaf h ok251 (by decide)
  have h252 : Low marked c252 := combine h ok252 (by decide) cover252 h250 h251
  have h253 : Low marked c253 := leaf h ok253 (by decide)
  have h254 : Low marked c254 := leaf h ok254 (by decide)
  have h255 : Low marked c255 := combine h ok255 (by decide) cover255 h253 h254
  have h256 : Low marked c256 := combine h ok256 (by decide) cover256 h252 h255
  have h257 : Low marked c257 := leaf h ok257 (by decide)
  have h258 : Low marked c258 := leaf h ok258 (by decide)
  have h259 : Low marked c259 := combine h ok259 (by decide) cover259 h257 h258
  have h260 : Low marked c260 := combine h ok260 (by decide) cover260 h259 h255
  have h261 : Low marked c261 := combine h ok261 (by decide) cover261 h256 h260
  have h262 : Low marked c262 := leaf h ok262 (by decide)
  have h263 : Low marked c263 := leaf h ok263 (by decide)
  have h264 : Low marked c264 := combine h ok264 (by decide) cover264 h262 h263
  have h265 : Low marked c265 := leaf h ok265 (by decide)
  have h266 : Low marked c266 := combine h ok266 (by decide) cover266 h263 h265
  have h267 : Low marked c267 := combine h ok267 (by decide) cover267 h264 h266
  have h268 : Low marked c268 := leaf h ok268 (by decide)
  have h269 : Low marked c269 := leaf h ok269 (by decide)
  have h270 : Low marked c270 := combine h ok270 (by decide) cover270 h268 h269
  have h271 : Low marked c271 := leaf h ok271 (by decide)
  have h272 : Low marked c272 := leaf h ok272 (by decide)
  have h273 : Low marked c273 := combine h ok273 (by decide) cover273 h271 h272
  have h274 : Low marked c274 := combine h ok274 (by decide) cover274 h270 h273
  have h275 : Low marked c275 := combine h ok275 (by decide) cover275 h267 h274
  have h276 : Low marked c276 := combine h ok276 (by decide) cover276 h261 h275
  have h277 : Low marked c277 := leaf h ok277 (by decide)
  have h278 : Low marked c278 := leaf h ok278 (by decide)
  have h279 : Low marked c279 := combine h ok279 (by decide) cover279 h277 h278
  have h280 : Low marked c280 := leaf h ok280 (by decide)
  have h281 : Low marked c281 := leaf h ok281 (by decide)
  have h282 : Low marked c282 := combine h ok282 (by decide) cover282 h280 h281
  have h283 : Low marked c283 := combine h ok283 (by decide) cover283 h279 h282
  have h284 : Low marked c284 := leaf h ok284 (by decide)
  have h285 : Low marked c285 := leaf h ok285 (by decide)
  have h286 : Low marked c286 := combine h ok286 (by decide) cover286 h284 h285
  have h287 : Low marked c287 := leaf h ok287 (by decide)
  have h288 : Low marked c288 := leaf h ok288 (by decide)
  have h289 : Low marked c289 := combine h ok289 (by decide) cover289 h287 h288
  have h290 : Low marked c290 := combine h ok290 (by decide) cover290 h286 h289
  have h291 : Low marked c291 := combine h ok291 (by decide) cover291 h283 h290
  have h292 : Low marked c292 := leaf h ok292 (by decide)
  have h293 : Low marked c293 := leaf h ok293 (by decide)
  have h294 : Low marked c294 := combine h ok294 (by decide) cover294 h292 h293
  have h295 : Low marked c295 := leaf h ok295 (by decide)
  have h296 : Low marked c296 := leaf h ok296 (by decide)
  have h297 : Low marked c297 := combine h ok297 (by decide) cover297 h295 h296
  have h298 : Low marked c298 := combine h ok298 (by decide) cover298 h294 h297
  have h299 : Low marked c299 := leaf h ok299 (by decide)
  have h300 : Low marked c300 := leaf h ok300 (by decide)
  have h301 : Low marked c301 := combine h ok301 (by decide) cover301 h299 h300
  have h302 : Low marked c302 := leaf h ok302 (by decide)
  have h303 : Low marked c303 := combine h ok303 (by decide) cover303 h300 h302
  have h304 : Low marked c304 := combine h ok304 (by decide) cover304 h301 h303
  have h305 : Low marked c305 := combine h ok305 (by decide) cover305 h298 h304
  have h306 : Low marked c306 := combine h ok306 (by decide) cover306 h291 h305
  have h307 : Low marked c307 := combine h ok307 (by decide) cover307 h276 h306
  have h308 : Low marked c308 := combine h ok308 (by decide) cover308 h249 h307
  have h309 : Low marked c309 := leaf h ok309 (by decide)
  have h310 : Low marked c310 := leaf h ok310 (by decide)
  have h311 : Low marked c311 := combine h ok311 (by decide) cover311 h309 h310
  have h312 : Low marked c312 := leaf h ok312 (by decide)
  have h313 : Low marked c313 := leaf h ok313 (by decide)
  have h314 : Low marked c314 := combine h ok314 (by decide) cover314 h312 h313
  have h315 : Low marked c315 := combine h ok315 (by decide) cover315 h311 h314
  have h316 : Low marked c316 := leaf h ok316 (by decide)
  have h317 : Low marked c317 := combine h ok317 (by decide) cover317 h313 h316
  have h318 : Low marked c318 := combine h ok318 (by decide) cover318 h311 h317
  have h319 : Low marked c319 := combine h ok319 (by decide) cover319 h315 h318
  have h320 : Low marked c320 := leaf h ok320 (by decide)
  have h321 : Low marked c321 := combine h ok321 (by decide) cover321 h316 h320
  have h322 : Low marked c322 := combine h ok322 (by decide) cover322 h317 h321
  have h323 : Low marked c323 := combine h ok323 (by decide) cover323 h318 h322
  have h324 : Low marked c324 := combine h ok324 (by decide) cover324 h319 h323
  have h325 : Low marked c325 := leaf h ok325 (by decide)
  have h326 : Low marked c326 := combine h ok326 (by decide) cover326 h325 h229
  have h327 : Low marked c327 := combine h ok327 (by decide) cover327 h230 h326
  have h328 : Low marked c328 := combine h ok328 (by decide) cover328 h327 h233
  have h329 : Low marked c329 := leaf h ok329 (by decide)
  have h330 : Low marked c330 := leaf h ok330 (by decide)
  have h331 : Low marked c331 := combine h ok331 (by decide) cover331 h329 h330
  have h332 : Low marked c332 := leaf h ok332 (by decide)
  have h333 : Low marked c333 := leaf h ok333 (by decide)
  have h334 : Low marked c334 := combine h ok334 (by decide) cover334 h332 h333
  have h335 : Low marked c335 := combine h ok335 (by decide) cover335 h331 h334
  have h336 : Low marked c336 := combine h ok336 (by decide) cover336 h233 h335
  have h337 : Low marked c337 := combine h ok337 (by decide) cover337 h328 h336
  have h338 : Low marked c338 := combine h ok338 (by decide) cover338 h324 h337
  have h339 : Low marked c339 := leaf h ok339 (by decide)
  have h340 : Low marked c340 := leaf h ok340 (by decide)
  have h341 : Low marked c341 := combine h ok341 (by decide) cover341 h339 h340
  have h342 : Low marked c342 := leaf h ok342 (by decide)
  have h343 : Low marked c343 := leaf h ok343 (by decide)
  have h344 : Low marked c344 := combine h ok344 (by decide) cover344 h342 h343
  have h345 : Low marked c345 := combine h ok345 (by decide) cover345 h341 h344
  have h346 : Low marked c346 := leaf h ok346 (by decide)
  have h347 : Low marked c347 := leaf h ok347 (by decide)
  have h348 : Low marked c348 := combine h ok348 (by decide) cover348 h346 h347
  have h349 : Low marked c349 := combine h ok349 (by decide) cover349 h331 h348
  have h350 : Low marked c350 := combine h ok350 (by decide) cover350 h345 h349
  have h351 : Low marked c351 := leaf h ok351 (by decide)
  have h352 : Low marked c352 := leaf h ok352 (by decide)
  have h353 : Low marked c353 := combine h ok353 (by decide) cover353 h351 h352
  have h354 : Low marked c354 := leaf h ok354 (by decide)
  have h355 : Low marked c355 := combine h ok355 (by decide) cover355 h351 h354
  have h356 : Low marked c356 := combine h ok356 (by decide) cover356 h353 h355
  have h357 : Low marked c357 := leaf h ok357 (by decide)
  have h358 : Low marked c358 := combine h ok358 (by decide) cover358 h354 h357
  have h359 : Low marked c359 := combine h ok359 (by decide) cover359 h355 h358
  have h360 : Low marked c360 := combine h ok360 (by decide) cover360 h356 h359
  have h361 : Low marked c361 := combine h ok361 (by decide) cover361 h350 h360
  have h362 : Low marked c362 := leaf h ok362 (by decide)
  have h363 : Low marked c363 := leaf h ok363 (by decide)
  have h364 : Low marked c364 := combine h ok364 (by decide) cover364 h362 h363
  have h365 : Low marked c365 := leaf h ok365 (by decide)
  have h366 : Low marked c366 := combine h ok366 (by decide) cover366 h320 h365
  have h367 : Low marked c367 := combine h ok367 (by decide) cover367 h364 h366
  have h368 : Low marked c368 := leaf h ok368 (by decide)
  have h369 : Low marked c369 := combine h ok369 (by decide) cover369 h362 h368
  have h370 : Low marked c370 := leaf h ok370 (by decide)
  have h371 : Low marked c371 := leaf h ok371 (by decide)
  have h372 : Low marked c372 := combine h ok372 (by decide) cover372 h370 h371
  have h373 : Low marked c373 := combine h ok373 (by decide) cover373 h369 h372
  have h374 : Low marked c374 := combine h ok374 (by decide) cover374 h367 h373
  have h375 : Low marked c375 := combine h ok375 (by decide) cover375 h363 h313
  have h376 : Low marked c376 := leaf h ok376 (by decide)
  have h377 : Low marked c377 := leaf h ok377 (by decide)
  have h378 : Low marked c378 := combine h ok378 (by decide) cover378 h376 h377
  have h379 : Low marked c379 := combine h ok379 (by decide) cover379 h375 h378
  have h380 : Low marked c380 := leaf h ok380 (by decide)
  have h381 : Low marked c381 := leaf h ok381 (by decide)
  have h382 : Low marked c382 := combine h ok382 (by decide) cover382 h380 h381
  have h383 : Low marked c383 := leaf h ok383 (by decide)
  have h384 : Low marked c384 := leaf h ok384 (by decide)
  have h385 : Low marked c385 := combine h ok385 (by decide) cover385 h383 h384
  have h386 : Low marked c386 := combine h ok386 (by decide) cover386 h382 h385
  have h387 : Low marked c387 := combine h ok387 (by decide) cover387 h379 h386
  have h388 : Low marked c388 := combine h ok388 (by decide) cover388 h374 h387
  have h389 : Low marked c389 := combine h ok389 (by decide) cover389 h361 h388
  have h390 : Low marked c390 := combine h ok390 (by decide) cover390 h338 h389
  have h391 : Low marked c391 := combine h ok391 (by decide) cover391 h308 h390
  have h392 : Low marked c392 := combine h ok392 (by decide) cover392 h194 h391
  have final := h392
  have size : c392.length = 32 := by decide
  unfold Low at final
  omega

#print axioms coreWindow

end Erdos64Retry
