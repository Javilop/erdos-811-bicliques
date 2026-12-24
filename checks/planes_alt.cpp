/*
 * Independent direct enumeration on the 3 by 3 plane.
 * Compile with c++ -O3 -std=c++20 planes_alt.cpp -o planes_alt.
 */
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

namespace {
using Counts = std::array<int,9>;
using Row = std::array<int,20>;
using Rows = std::vector<Row>;
using Lists = std::vector<Counts>;

void demand(bool ok, const char* message) {
    if (!ok) {
        std::cerr << "Failed check for " << message << '\n';
        std::exit(EXIT_FAILURE);
    }
}

int sum(int x, int y) {
    return (x + y)%3 + 3*((x/3 + y/3)%3);
}

Lists actions() {
    Lists group;
    for (int i=1; i<9; ++i) for (int j=1; j<9; ++j) {
        Counts f{};
        for (int x=1; x<9; ++x) f[x] = x%3 ? sum(f[x-1],i) : sum(f[x-3],j);
        Counts g = f;
        std::sort(g.begin(),g.end());
        if (std::adjacent_find(g.begin(),g.end()) == g.end()) group.push_back(f);
    }
    demand(group.size()==48,"linear group");
    return group;
}

const Lists linear = actions();

bool keep(const Counts& a, int mode) {
    if (!a[0]) return false;
    for (const Counts& f : linear) for (int t=0; t<(mode==2 ? 9 : 1); ++t) {
        Counts copy{};
        for (int i=0; i<9; ++i) copy[sum(f[i],t)] = a[i];
        if (copy > a) return false;
    }
    return true;
}

void generate(Lists& out, Counts& a, int x, int left, int p) {
    if (x==9) {
        if (!left) out.push_back(a);
        return;
    }
    for (a[x]=0; a[x]<=std::min(p,left); ++a[x])
        generate(out,a,x+1,left-a[x],p);
}

bool valid(const Counts& a, const Counts& b, int mode, int p) {
    if (mode==0 && !b[0]) return false;
    for (int x=0; x<9; ++x) {
        int y = sum(x,x);
        int count = (mode>0 ? a[y] : 0) + (mode==2 ? b[y] : 0);
        for (int j=0; j<9; ++j) count += a[sum(x,sum(j,j))]*b[j];
        if (count != p + (x==0 && mode!=2)) return false;
    }
    return true;
}

int inverse(int x, int p) {
    for (int i=1; i<p; ++i) if ((x*i)%p==1) return i;
    std::abort();
}

int last(const Row& r) {
    for (int i=19; i>=0; --i) if (r[i]) return i;
    return -1;
}

struct Search {
    int p;
    Rows equal, unequal;
    std::array<Rows,20> forbid{};
    Row chosen{};
    std::uint64_t nodes=0;
    explicit Search(int prime) : p(prime) {}

    // Replace the last variable in an equation everywhere else.
    void substitute(const Row& eq, int j, Rows& rows) const {
        int u = inverse(eq[j],p);
        for (auto& row : rows) if (row[j]) {
            int m = p-(row[j]*u)%p;
            for (int i=0; i<=j; ++i) row[i]=(row[i]+eq[i]*m)%p;
        }
    }

    bool extend(int j) {
        ++nodes;
        if (j==20) return true;
        if (forbid[j].empty()) {
            bool needed = false;
            for (int i=j+1; i<20; ++i)
                for (const auto& r : forbid[i]) if (r[j]) needed=true;
            if (!needed) return extend(j+1);
        }
        // Every coordinate is tried without a scaling convention.
        unsigned choices=(1u<<p)-1;
        for (const auto& r : forbid[j]) {
            int sum1=0;
            for (int i=0; i<j; ++i) sum1+=chosen[i]*r[i];
            choices &= ~(1u<<((sum1*r[j])%p));
            if (!choices) return false;
        }
        for (int x=0; x<p; ++x) if (choices & (1u<<x)) {
            chosen[j]=x;
            if (extend(j+1)) return true;
        }
        return false;
    }

    bool solve() {
        while (!equal.empty()) {
            Row eq=equal.back();
            equal.pop_back();
            int j=last(eq);
            if (j<0) continue;
            substitute(eq,j,equal);
            substitute(eq,j,unequal);
        }
        for (auto r : unequal) {
            int j=last(r);
            if (j<0) return false;
            r[j]=p-inverse(r[j],p);
            forbid[j].push_back(r);
        }
        return extend(0);
    }
};

std::uint64_t lift(const Counts& a, const Counts& b, int mode, int p) {
    std::vector<int> v;
    for (int x=0; x<9; ++x) v.insert(v.end(),a[x],x);
    int f=static_cast<int>(v.size());
    for (int x=0; x<9; ++x) v.insert(v.end(),b[x],x);
    int n=static_cast<int>(v.size());
    std::array<Rows,9> labels{};
    auto put = [&](int i,int j) {
        Row r{};
        ++r[i]; ++r[j];
        labels[sum(v[i],v[j])].push_back(r);
    };
    for (int i=0; i<f; ++i) for (int j=f; j<n; ++j)
        if (mode!=0 || i!=0 || j!=f) put(i,j);
    if (mode==1) for (int i=1; i<f; ++i) put(i,i);
    if (mode==2) for (int i=0; i<n; ++i) put(i,i);

    Search t(p);
    for (const auto& block : labels) {
        demand(static_cast<int>(block.size())==p, "label counts");
        Row sums{};
        for (int i=0; i<p; ++i) {
            for (int x=0; x<n; ++x) sums[x]=(sums[x]+block[i][x])%p;
            for (int j=0; j<i; ++j) {
                Row r{};
                for (int x=0; x<n; ++x) r[x]=(block[i][x]+p-block[j][x])%p;
                t.unequal.push_back(r);
            }
        }
        t.equal.push_back(sums);
    }
    Row zero{};
    zero[0]=1;
    t.equal.push_back(zero);
    if (mode==0) {
        Row other{};
        other[f]=1;
        t.equal.push_back(other);
    }
    demand(!t.solve(),"lift exclusion");
    return t.nodes;
}

void run(int k, int p, int mode, int expected) {
    Counts a{};
    Lists first,second;
    generate(first,a,0,k-(mode==2),p);
    generate(second,a,0,k-(mode!=0),p);
    std::uint64_t pairs=0, rows=0, visits=0;
    for (const auto& x : first) if (keep(x,mode)) {
        ++rows;
        for (const auto& y : second) if (valid(x,y,mode,p)) {
            ++pairs;
            visits+=lift(x,y,mode,p);
        }
    }
    demand(pairs==static_cast<unsigned>(expected),"pair counts");
    std::cout << k << ' ' << mode << ' ' << rows << ' ' << pairs << ' ' << visits << '\n';
}

void controls(int p) {
    Search t(p);
    Row r{};
    r[0]=r[1]=1;
    t.equal.push_back(r);
    r[0]=1; r[1]=0;
    t.unequal.push_back(r);
    Search u=t;
    u.equal.push_back(r);
    demand(t.solve() && !u.solve(),"positive and negative system controls");
}
}

int main() {
    controls(7);
    controls(11);
    std::cout << "k mode first pairs visits\n";
    for (int i=0; i<3; ++i) {
        run(8,7,i,std::array<int,3>{1,3,24}[i]);
        run(10,11,i,2);
    }
    std::cout << "Passed direct enumeration, systems and controls\n";
}
