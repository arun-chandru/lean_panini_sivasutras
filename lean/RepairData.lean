import Spec

/-! Explicit repair witnesses. Each selected interval is encoded as a
    zero-based start and a length; removed rows use the sentinel (0,0).
    The historical word with h removed is a common suffix in which all
    29 h-free rows have an interval witness. Repair.lean checks each word
    and each retained span against the separately frozen edition tables. -/
set_option autoImplicit false
namespace Panini.Project3.RepairProof
open Panini.Project3

structure Arm where
  a : Key
  b : Key
  c : Key
  x : Sound
  y : Sound
  z : Sound

def obstructions : List Arm := [
  ⟨.aT, .iN, .jhaL, .a, .l, .jh⟩,
  ⟨.aT, .iN, .shaL, .a, .l, .palS⟩,
  ⟨.aT, .jhaL, .haSh, .a, .kh, .l⟩,
  ⟨.aT, .shaL, .haSh, .a, .palS, .l⟩,
  ⟨.aNSecond, .jhaL, .haSh, .a, .kh, .palN⟩,
  ⟨.aNSecond, .shaL, .haSh, .a, .palS, .palN⟩,
  ⟨.aM, .shaL, .haSh, .a, .palS, .jh⟩,
  ⟨.iN, .jhaL, .haSh, .i, .kh, .palN⟩,
  ⟨.iN, .shaL, .haSh, .i, .palS, .palN⟩]

private def unanchored : List Sound :=
  [.a, .i, .u, .vocalicR, .vocalicL, .e, .o, .ai, .au, .y, .v, .r, .l, .palN, .m, .velN, .retN, .n, .jh, .bh, .gh, .retDh, .dh, .j, .b, .g, .retD, .d, .kh, .ph, .ch, .retTh, .th, .c, .retT, .t, .k, .p, .palS, .retS, .dentalS]

def aTHaSh : List Sound :=
  [.d, .retD, .g, .b, .j, .dh, .retDh, .gh, .bh, .jh, .n, .retN, .velN, .m, .palN, .a, .l, .r, .v, .y, .au, .ai, .o, .e, .vocalicL, .vocalicR, .u, .i, .h, .palS, .retS, .dentalS, .jh, .bh, .gh, .retDh, .dh, .j, .b, .g, .retD, .d, .kh, .ph, .ch, .retTh, .th, .c, .retT, .t, .k, .p, .r, .l, .palN, .m, .velN, .retN, .n, .v, .y, .a, .i, .u, .vocalicR, .vocalicL, .e, .o, .ai, .au] ++ unanchored

def aTHaShEditorialSpan : Key → Nat × Nat
  | .aK => (61, 5)
  | .aC => (61, 9)
  | .aNFirst => (61, 3)
  | .aNSecond => (15, 14)
  | .aM => (10, 19)
  | .aL => (0, 52)
  | .aSh => (0, 29)
  | .iK => (24, 4)
  | .iC => (20, 8)
  | .iN => (16, 13)
  | .uK => (24, 3)
  | .eNg => (22, 2)
  | .eC => (20, 4)
  | .aiC => (20, 2)
  | .khaY => (42, 10)
  | .khaR => (98, 13)
  | .row18 => (10, 3)
  | .caR => (103, 8)
  | .chaV => (44, 6)
  | .jaSh => (0, 5)
  | .jhaY => (32, 20)
  | .jhaR => (29, 23)
  | .jhaL => (28, 24)
  | .jhaSh => (0, 10)
  | .jhaRetroS => (5, 5)
  | .baSh => (0, 4)
  | .row28 => (5, 4)
  | .maY => (84, 24)
  | .yaPalN => (79, 11)
  | .yaN => (16, 4)
  | .yaM => (52, 9)
  | .yaY => (32, 29)
  | .yaR => (29, 32)
  | .raL => (28, 31)
  | .vaL => (28, 32)
  | .vaSh => (80, 18)
  | .shaR => (29, 3)
  | .shaL => (28, 4)
  | .haL => (28, 33)
  | _ => (0, 0)

def aTHaShPrintedSpan : Key → Nat × Nat
  | .row28 => (0, 9)
  | k => aTHaShEditorialSpan k

def iNHaSh : List Sound :=
  [.d, .retD, .g, .b, .j, .dh, .retDh, .gh, .bh, .jh, .n, .retN, .velN, .m, .palN, .l, .r, .v, .y, .au, .ai, .o, .e, .vocalicL, .vocalicR, .u, .i, .a, .h, .palS, .retS, .dentalS, .jh, .bh, .gh, .retDh, .dh, .j, .b, .g, .retD, .d, .kh, .ph, .ch, .retTh, .th, .c, .retT, .t, .k, .p, .r, .l, .palN, .m, .velN, .retN, .n, .v, .y, .a, .i, .u, .vocalicR, .vocalicL, .e, .o, .ai, .au] ++ unanchored

def iNHaShEditorialSpan : Key → Nat × Nat
  | .aK => (23, 5)
  | .aC => (19, 9)
  | .aT => (16, 13)
  | .aNFirst => (25, 3)
  | .aNSecond => (15, 14)
  | .aM => (10, 19)
  | .aL => (0, 52)
  | .aSh => (0, 29)
  | .iK => (23, 4)
  | .iC => (19, 8)
  | .uK => (23, 3)
  | .eNg => (21, 2)
  | .eC => (19, 4)
  | .aiC => (19, 2)
  | .khaY => (42, 10)
  | .khaR => (98, 13)
  | .row18 => (10, 3)
  | .caR => (103, 8)
  | .chaV => (44, 6)
  | .jaSh => (0, 5)
  | .jhaY => (32, 20)
  | .jhaR => (29, 23)
  | .jhaL => (28, 24)
  | .jhaSh => (0, 10)
  | .jhaRetroS => (5, 5)
  | .baSh => (0, 4)
  | .row28 => (5, 4)
  | .maY => (84, 24)
  | .yaPalN => (8, 11)
  | .yaN => (15, 4)
  | .yaM => (10, 9)
  | .yaY => (32, 29)
  | .yaR => (29, 32)
  | .raL => (28, 31)
  | .vaL => (28, 32)
  | .vaSh => (0, 18)
  | .shaR => (29, 3)
  | .shaL => (28, 4)
  | .haL => (28, 33)
  | _ => (0, 0)

def iNHaShPrintedSpan : Key → Nat × Nat
  | .row28 => (0, 9)
  | k => iNHaShEditorialSpan k

def jhaLShaL : List Sound :=
  [.dentalS, .retS, .palS, .p, .k, .t, .retT, .c, .th, .retTh, .ch, .ph, .kh, .d, .retD, .g, .b, .j, .dh, .retDh, .gh, .bh, .jh, .n, .retN, .velN, .m, .palN, .l, .r, .h, .v, .y, .i, .u, .vocalicR, .vocalicL, .e, .o, .ai, .au, .a, .palN, .m, .velN, .retN, .n, .jh, .bh, .gh, .retDh, .dh, .j, .b, .g, .retD, .d] ++ unanchored

def jhaLShaLEditorialSpan : Key → Nat × Nat
  | .aK => (57, 5)
  | .aC => (33, 9)
  | .aT => (29, 13)
  | .aNFirst => (57, 3)
  | .aNSecond => (28, 14)
  | .aM => (23, 19)
  | .aL => (0, 42)
  | .aSh => (13, 29)
  | .iK => (33, 4)
  | .iC => (33, 8)
  | .iN => (28, 13)
  | .uK => (34, 3)
  | .eNg => (37, 2)
  | .eC => (37, 4)
  | .aiC => (39, 2)
  | .khaY => (3, 10)
  | .khaR => (0, 13)
  | .row18 => (23, 3)
  | .caR => (0, 8)
  | .chaV => (5, 6)
  | .jaSh => (13, 5)
  | .jhaY => (3, 20)
  | .jhaR => (0, 23)
  | .jhaSh => (13, 10)
  | .jhaRetroS => (18, 5)
  | .baSh => (13, 4)
  | .row28 => (18, 4)
  | .maY => (3, 24)
  | .yaPalN => (66, 11)
  | .yaN => (66, 4)
  | .yaM => (66, 9)
  | .yaY => (66, 29)
  | .yaR => (66, 32)
  | .raL => (0, 31)
  | .vaL => (0, 32)
  | .vaSh => (67, 18)
  | .shaR => (0, 3)
  | .haL => (0, 33)
  | .haSh => (13, 20)
  | _ => (0, 0)

def jhaLShaLPrintedSpan : Key → Nat × Nat
  | .row28 => (13, 9)
  | k => jhaLShaLEditorialSpan k

end Panini.Project3.RepairProof
