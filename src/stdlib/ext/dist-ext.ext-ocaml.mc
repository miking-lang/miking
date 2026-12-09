

include "map.mc"
include "ocaml/ast.mc"
include "string.mc"
include "mexpr/ast-builder.mc"

let distExtMap =
  use OCamlTypeAst in
  mapFromSeq cmpString
  [
    ("externalSetSeed", [
      { expr = "
        fun seed -> (
          Random.init seed;
          Owl_base_stats_prng.init seed;
          Owl_stats_prng.sfmt_seed seed;
          Owl_stats_prng.ziggurat_init ()
        )",
        ty = tyarrows_ [tyint_, otyunit_],
        libraries = ["owl"],
        cLibraries = []
      }
    ])
  ]
