module test_self (
    input  wire [7:0] ripple_a,
    input  wire [7:0] ripple_b,
    input  wire       ripple_cin,
    input  wire [7:0] tree_a,
    input  wire [7:0] tree_b,
    input  wire       tree_cin,
    output wire [8:0] ripple_result,
    output wire [8:0] tree_result
);
    // Independent operands retain both adders through synthesis.
    wire [7:0] ripple_p;
    wire [7:0] ripple_g;
    wire [8:0] ripple_c;

    assign ripple_p = ripple_a ^ ripple_b;
    assign ripple_g = ripple_a & ripple_b;
    assign ripple_c[0] = ripple_cin;

    for (genvar i = 0; i < 8; i = i + 1) begin : gen_ripple
        assign ripple_c[i + 1] = ripple_g[i] | (ripple_p[i] & ripple_c[i]);
    end

    assign ripple_result = {ripple_c[8], ripple_p ^ ripple_c[7:0]};

    // Three parallel-prefix stages combine spans of 1, 2, and 4 bits.
    wire [7:0] prefix_p [0:3];
    wire [7:0] prefix_g [0:3];
    wire [8:0] tree_c;

    assign prefix_p[0] = tree_a ^ tree_b;
    assign prefix_g[0] = tree_a & tree_b;
    assign tree_c[0] = tree_cin;

    for (genvar stage = 0; stage < 3; stage = stage + 1) begin : gen_stage
        localparam integer SPAN = 1 << stage;

        for (genvar i = 0; i < 8; i = i + 1) begin : gen_bit
            if (i >= SPAN) begin : gen_merge
                assign prefix_p[stage + 1][i] =
                    prefix_p[stage][i] & prefix_p[stage][i - SPAN];
                assign prefix_g[stage + 1][i] =
                    prefix_g[stage][i] |
                    (prefix_p[stage][i] & prefix_g[stage][i - SPAN]);
            end else begin : gen_forward
                assign prefix_p[stage + 1][i] = prefix_p[stage][i];
                assign prefix_g[stage + 1][i] = prefix_g[stage][i];
            end
        end
    end

    for (genvar i = 0; i < 8; i = i + 1) begin : gen_tree_carry
        assign tree_c[i + 1] = prefix_g[3][i] | (prefix_p[3][i] & tree_cin);
    end

    assign tree_result = {tree_c[8], prefix_p[0] ^ tree_c[7:0]};
endmodule
