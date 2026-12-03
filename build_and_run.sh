#!/bin/bash

set -e

# Step1: generate Makefile
rocq makefile -f _CoqProject -o Makefile

# Step2: compile Rocq project
make -B
echo -e "✅ Rocq formalization compiled successfully"

# Step3: init Dune project if needed
cd src
if [ ! -f ocaml_try/dune-project ]; then
  dune init proj ocaml_try
fi

# Step4: Copy OCaml related files
cp -r ./ocaml/{extraction,hiparser} ./ocaml_try/
cp ./ocaml/{dune,generate_lofir.ml,nodehelper.ml,pair2string.ml,printfir_pair.ml,printfir.ml,transfast.ml,transhiast_without_inline.ml,transhiast.ml} ./ocaml_try/

# Step5: build OCaml project
cd ocaml_try
dune build
echo -e "✅ OCaml implementation built"
echo -e "🚀 Running demo on sample circuit..."

# Step6: run test
./_build/default/generate_lofir.exe ../ocaml/demo/chiselbook/FormalSimple.fir
if [ ! -s ../ocaml/demo/chiselbook/FormalSimple.lo.fir ]; then
  echo "Error: smoke test did not generate a non-empty output file." >&2
  exit 1
fi
echo -e "🎉 Smoke test completed successfully!"
