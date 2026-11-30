import VersoManual
import VersoBlueprint.PreviewManifest
import GRHBlueprint.Blueprint

open Verso Doc
open Verso.Genre Manual

-- Capture (`blueprint_render_model%`) walks the GRH environment once; VBP
-- shares that inspection across nodes since 09dcfb6c. Bounded at GRH's own
-- 4000000 heartbeats, which the 20-node capture must stay within.
set_option maxHeartbeats 4000000 in
def main (args : List String) : IO UInt32 :=
  Informal.PreviewManifest.blueprintMainWithPreviewData
    (%doc GRHBlueprint.Blueprint)
    args
    (extensionImpls := by exact extension_impls%)
