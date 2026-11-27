#ifndef C2IR_IQ_PRIORITY_SELECT_HPP
#define C2IR_IQ_PRIORITY_SELECT_HPP

#include <stdint.h>

template<int N>
void iq_select_naive(const bool (&valid)[N], const bool (&ready)[N],
                     bool &grant_valid, uint32_t &grant_idx) {
    grant_valid = false;
    grant_idx = 0;
    for (int i = 0; i < N; i++) {
        if (valid[i] && ready[i]) {
            grant_valid = true;
            grant_idx = i;
            break;
        }
    }
}

template<int N>
void iq_select_tree(const bool (&valid)[N], const bool (&ready)[N],
                    bool &grant_valid, uint32_t &grant_idx) {
    static_assert(N > 0 && (N & (N - 1)) == 0, "N must be a power of two");

    bool winner[N];
    uint32_t index[N];
    for (int i = 0; i < N; i++) {
        winner[i] = valid[i] && ready[i];
        index[i] = i;
    }
    // Each layer writes its parents in ascending order. A parent write
    // cannot overwrite a child that a later parent in that layer reads.
    for (int span = N / 2; span > 0; span /= 2) {
        for (int i = 0; i < span; i++) {
            index[i] = winner[2 * i] ? index[2 * i] : index[2 * i + 1];
            winner[i] = winner[2 * i] || winner[2 * i + 1];
        }
    }
    grant_valid = winner[0];
    grant_idx = winner[0] ? index[0] : 0;
}

#endif
