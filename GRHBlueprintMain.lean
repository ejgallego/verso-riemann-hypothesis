import VersoManual
import VersoBlueprint.PreviewManifest
import GRHBlueprint

open Verso Doc
open Verso.Genre Manual

-- Capture (`blueprint_render_model%`) walks the GRH environment once; VBP
-- shares that inspection across nodes. Keep the upstream four-million-heartbeat bound.
set_option maxHeartbeats 4000000 in
def main (args : List String) : IO UInt32 :=
  Informal.PreviewManifest.blueprintMainWithPreviewData
    (%doc GRHBlueprint.Blueprint)
    args
    (extensionImpls := by exact extension_impls%)
    (config := GRHBlueprint.siteConfig)
