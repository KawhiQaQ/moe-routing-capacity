// One batch, replayed in token order. One independent lane per physical copy.
// Store-and-forward, bidirectional ring. A packet occupies one link for one unit
// and one expert lane for compute_ticks. Dispatch and combine share the links.
#include <algorithm>
#include <cstdint>
#include <queue>
#include <vector>

struct Event {
    int64_t at;
    int64_t tie;
    int token, chip;
    bool returning;
    bool operator<(const Event& other) const {
        return at != other.at ? at > other.at : tie > other.tie;
    }
};

extern "C" void replay(int n, int experts, int chips, int mode, int capacity,
                       int compute_ticks, int network, const int* first, const int* backup,
                       const int* source, const int* copies, double* out) {
    std::vector<int> offset(experts + 1);
    for (int i = 0; i < experts; ++i) offset[i+1] = offset[i]+copies[i];
    std::vector<int> loads(offset.back()), dest(n, -1), total(experts);
    int dropped = 0;
    for (int t=0; t<n; ++t) {
        int a=first[t], b=backup[t], e=a;
        if (mode == 1 && int64_t(total[a])*copies[b] > int64_t(total[b])*copies[a]) e=b;
        if (mode == 2 && total[a] >= capacity*copies[a]) e=b;
        if (capacity >= 0 && total[e] >= capacity*copies[e]) { ++dropped; continue; }
        int lane = offset[e] + total[e] % copies[e];
        ++total[e]; ++loads[lane]; dest[t]=lane;
    }
    int peak=*std::max_element(loads.begin(),loads.end());
    out[0]=peak; out[1]=dropped; out[2]=int64_t(peak)*compute_ticks; out[3]=0;
    if (!network) return;
    std::priority_queue<Event> queue;
    int64_t ticket=0, barrier=0, hops=0;
    for (int t=0;t<n;++t) if (dest[t]>=0) queue.push({0,ticket++,t,source[t],false});
    std::vector<int64_t> lane_free(loads.size()), link_free(2*chips);
    while (!queue.empty()) {
        Event ev=queue.top(); queue.pop();
        int lane=dest[ev.token], goal=ev.returning ? source[ev.token] : lane % chips;
        if (ev.chip == goal) {
            if (ev.returning) { barrier=std::max(barrier,ev.at); continue; }
            auto& free=lane_free[lane];
            free=std::max(free,ev.at)+compute_ticks;
            queue.push({free,ticket++,ev.token,ev.chip,true});
        } else {
            int cw=(goal-ev.chip+chips)%chips;
            bool right= cw <= chips-cw;
            int next=(ev.chip+(right ? 1 : chips-1)) % chips;
            auto& free=link_free[2*ev.chip+int(right)];
            free=std::max(free,ev.at)+1; ++hops;
            queue.push({free,ticket++,ev.token,next,ev.returning});
        }
    }
    out[2]=double(barrier); out[3]=double(hops);
}
