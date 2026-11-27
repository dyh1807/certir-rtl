#ifndef C2IR_RENAME_FREELIST_PREFIX_HPP
#define C2IR_RENAME_FREELIST_PREFIX_HPP

#include <stdint.h>

template<int N>
void freelist_alloc_naive(const bool (&free_mask)[N], const bool (&req_valid)[4],
                          uint32_t &free_count, bool (&alloc_ok)[4],
                          uint32_t (&alloc_idx)[4]) {
    uint32_t rank[4];
    uint32_t requests = 0;
    for (int k = 0; k < 4; k++) {
        requests += req_valid[k];
        rank[k] = requests;
        alloc_ok[k] = false;
        alloc_idx[k] = 0;
    }
    free_count = 0;
    for (int i = 0; i < N; i++) {
        free_count += free_mask[i];
        if (free_mask[i]) {
            for (int k = 0; k < 4; k++) {
                if (req_valid[k] && free_count == rank[k]) {
                    alloc_ok[k] = true;
                    alloc_idx[k] = i;
                }
            }
        }
    }
}

template<int N>
void freelist_alloc_tree(const bool (&free_mask)[N], const bool (&req_valid)[4],
                         uint32_t &free_count, bool (&alloc_ok)[4],
                         uint32_t (&alloc_idx)[4]) {
    static_assert(N > 0 && (N & (N - 1)) == 0, "N must be a power of two");

    uint32_t rank[4];
    uint32_t requests = 0;
    for (int k = 0; k < 4; k++) {
        requests += req_valid[k];
        rank[k] = requests;
    }

    uint32_t prefix[N];
    uint32_t scratch[N];
    uint32_t count[N];
    for (int i = 0; i < N; i++) {
        prefix[i] = free_mask[i];
        count[i] = free_mask[i];
    }
    // All entries at a given stride read the preceding prefix layer.
    for (int stride = 1; stride < N; stride *= 2) {
        for (int i = 0; i < N; i++) {
            scratch[i] = i < stride ? prefix[i] : prefix[i] + prefix[i - stride];
        }
        for (int i = 0; i < N; i++) {
            prefix[i] = scratch[i];
        }
    }
    for (int span = N / 2; span > 0; span /= 2) {
        for (int i = 0; i < span; i++) {
            count[i] = count[2 * i] + count[2 * i + 1];
        }
    }
    free_count = count[0];

    for (int k = 0; k < 4; k++) {
        bool match[N];
        uint32_t index[N];
        for (int i = 0; i < N; i++) {
            match[i] = req_valid[k] && (free_mask[i] && prefix[i] == rank[k]);
            index[i] = match[i] ? i : 0;
        }
        // Each active request matches at most one free entry.
        for (int span = N / 2; span > 0; span /= 2) {
            for (int i = 0; i < span; i++) {
                match[i] = match[2 * i] || match[2 * i + 1];
                index[i] = index[2 * i] | index[2 * i + 1];
            }
        }
        alloc_ok[k] = match[0];
        alloc_idx[k] = index[0];
    }
}

#endif
