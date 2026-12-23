/-
  TileCert.Isa.Soundness
  ======================
  Umbrella re-export of TileCert's formally verified ISA soundness modules:
  - `TileCert.Isa.Soundness.Core` — bitwise/bank-congruence foundations, NVPTX
    & AMDGPU CDNA3/CDNA4 abstract interpreters, and GCD affine-loop lifting.
  - `TileCert.Isa.Soundness.CertAst` — string-free indexed certificate ASTs
    (`PtxCertInstr`, `AmdCertInstr`) for fast kernel `by decide` proofs.
  - `TileCert.Isa.Soundness.CfgAndSafety` — verified multi-block CFG witness
    checkers and lifted SMEM/LDS bounds safety & write-race freedom.
  - `TileCert.Isa.Soundness.Sass` — compiled NVIDIA SASS `KnownBits32`, TMA,
    WGMMA/UMMA descriptor pairs, `SHFL.BFLY`, and TMEM soundness proofs.
-/

import TileCert.Isa.Soundness.Core
import TileCert.Isa.Soundness.CertAst
import TileCert.Isa.Soundness.CfgAndSafety
import TileCert.Isa.Soundness.CfgEmit
import TileCert.Isa.Soundness.Sass
