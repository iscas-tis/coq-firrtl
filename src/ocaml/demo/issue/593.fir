circuit top_mod :
  module mod_2 :
    input clock: Clock
    input reset: UInt<1>
    input inp_a: {inp_d: UInt<14>}
  module top_mod :
    input clock: Clock
    input reset: UInt<1>
    inst U0 of mod_2
    U0 is invalid
    U0.reset <= reset
    U0.clock <= clock