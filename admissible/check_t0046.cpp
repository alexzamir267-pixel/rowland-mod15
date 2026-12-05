#include <array>
#include <bitset>
#include <cassert>
#include <iostream>
#include <gmpxx.h>
#include <algorithm>
#include <string>
#include <cstdlib>
#include <numeric>
#include <vector>

constexpr int depth = 5;
constexpr std::array primes{3,5,7,11,13};
using Masks = std::array<unsigned, primes.size()>;
using Lift = std::bitset<195>;

struct PrimeTable {
    std::vector<int> values;
    std::vector<mpz_class> below;
    std::vector<unsigned long> inverse;
    std::array<int, 20001> index{};
    PrimeTable() {
        index.fill(-1);
        mpz_class product=1;
        for (int p=2;p<=20000;++p) {
            bool prime=true;
            for (int q:values) {
                if (q*q>p) break;
                if (p%q==0) { prime=false; break; }
            }
            if (!prime) continue;
            index[p]=static_cast<int>(values.size());
            values.push_back(p);
            below.push_back(product);
            unsigned long inv=1;
            while (mpz_fdiv_ui(product.get_mpz_t(),p)*inv%p!=1) ++inv;
            inverse.push_back(inv);
            product*=p;
        }
    }
};

const PrimeTable table;

struct WitnessSearch {
    int m;
    const std::array<int, depth+1>& window;
    std::array<std::vector<int>,13> large;
    std::array<int,depth> factors{};
    std::array<int,depth+1> offsets{};
    std::array<int,depth> classes{};
    unsigned long digits=0;
    bool wrong=false;

    WitnessSearch(int modulus,const std::array<int, depth+1>& w, bool negative):m(modulus),window(w),wrong(negative) {
        for(int p:table.values) if(p>m) large[p%m].push_back(p);
    }

    int allowed(int q, int length) const {
        int forced=-1;
        if(q==2) forced=1;
        if(q==m) forced=window.front();
        std::array<int,depth+1> forbidden{};
        int used=0;
        if(q==3) forbidden[used++]=1;
        for(int i=0;i<length;++i) {
            const int r=(q-offsets[i]%q)%q;
            if(factors[i]==q) {
                if(forced>=0 && forced!=r) return -1;
                forced=r;
            } else if(factors[i]>q) forbidden[used++]=r;
        }
        const auto end=forbidden.begin()+used;
        if(forced>=0) return std::find(forbidden.begin(),end,forced)==end ? forced : -1;
        for(int r=0;r<q;++r) if(std::find(forbidden.begin(),end,r)==end) return r;
        return -1;
    }

    bool feasible(int length) const {
        for(int q:{2,3,5,m}) if(allowed(q,length)<0) return false;
        for(int i=0;i<length;++i)
            if(factors[i]>5 && factors[i]!=m && allowed(factors[i],length)<0) return false;
        return true;
    }

    void verify() {
        const int top=std::max(m,*std::max_element(factors.begin(),factors.end()));
        mpz_class seed=0;
        for(std::size_t i=0;table.values[i]<=top;++i) {
            const int q=table.values[i], wanted=allowed(q,depth);
            assert(wanted>=0);
            const auto current=mpz_fdiv_ui(seed.get_mpz_t(),q);
            const auto shift=((static_cast<unsigned long>(wanted)+q-current)*table.inverse[i])%q;
            if(shift) mpz_addmul_ui(seed.get_mpz_t(),table.below[i].get_mpz_t(),shift);
        }
        if(seed<5) seed+=table.below[table.index[top]]*top;
        if(wrong) seed+=2;  // Negative control: break the first window residue.
        digits=std::max(digits,static_cast<unsigned long>(seed.get_str().size()));
        assert(seed>=5 && mpz_odd_p(seed.get_mpz_t()) && mpz_fdiv_ui(seed.get_mpz_t(),3)!=1);
        mpz_class common;
        for(int i=0;i<depth;++i) {
            const int p=factors[i];
            assert(mpz_fdiv_ui(seed.get_mpz_t(),m)==static_cast<unsigned>(window[i]));
            assert(table.index[p]>=0 && mpz_divisible_ui_p(seed.get_mpz_t(),p));
            mpz_gcd(common.get_mpz_t(),seed.get_mpz_t(),table.below[table.index[p]].get_mpz_t());
            assert(common==1);
            seed+=p-1;
        }
        assert(mpz_fdiv_ui(seed.get_mpz_t(),m)==static_cast<unsigned>(window.back()));
    }

    bool search(int k, int limit, int& budget) {
        if(k==depth) { verify(); return true; }
        const int d=classes[k];
        const auto try_prime=[&](int p) {
            if(budget==0) return false;
            --budget;
            factors[k]=p;
            offsets[k+1]=offsets[k]+p-1;
            return feasible(k+1) && search(k+1,limit,budget);
        };
        for(int p:primes)
            if(p<=m && p%m==d && try_prime(p)) return true;
        if(d!=0) {
            for(int i=0;i<limit && i<static_cast<int>(large[d].size()) && budget;++i)
                if(try_prime(large[d][i])) return true;
        }
        return false;
    }

    bool run() {
        for(int i=0;i<depth;++i) classes[i]=(window[i+1]-window[i]+1+m)%m;
        for(auto [limit,budget]:{std::pair{8,1200},std::pair{40,6000},
                                 std::pair{200,40000},std::pair{1000,120000}})
            if(search(0,limit,budget)) return true;
        return false;
    }
};

struct Counter {
    int m, M;
    std::vector<std::vector<int>> outgoing;
    std::array<int, depth+1> window{};
    std::array<long, depth+1> counts{};
    std::array<long, depth+1> rejected{};
    long explained = 0;
    long unexplained = 0;
    long verified = 0, unresolved = 0;
    WitnessSearch witness;

    explicit Counter(int modulus, bool negative): m(modulus), M(15 * m), outgoing(M), witness(m,window,negative) {
        for (int r=0; r<M; ++r) {
            if (r%3 == 1) continue;
            const int g=std::gcd(r,M);
            const auto add=[&](int p){ outgoing[r].push_back((r+p-1)%M); };
            for(int p=1; p<=M; ++p) {
                if (g==1) {
                    if (std::gcd(p,M)==1) add(p);
                } else {
                    bool prime=p>=3 && p%2==1;
                    for(int d=3; d*d<=p; d+=2) if(p%d==0) prime=false;
                    if (prime && (g%p==0 || M%p!=0)) add(p);
                    if (prime && g%p==0) break;
                }
            }
        }
    }

    bool extend(Masks& masks, int p, int d) const {
        for (unsigned j=0; j<primes.size() && primes[j]<=m; ++j) {
            const int q=primes[j];
            auto residues=masks[j];
            if (p==0 || p>q) residues &= ~1u;
            if (p==q) residues &= 1u;
            if (!residues) return false;
            if(p==0 && m%q!=0) {
                // With one possible starting residue the only forbidden target
                // is that residue minus one. Two starts cover the whole ring.
                const unsigned all=(1u<<q)-1;
                if (residues & (residues-1)) masks[j]=all;
                else {
                    const int r=__builtin_ctz(residues);
                    masks[j]=all ^ (1u<<((r+q-1)%q));
                }
            } else {
                const unsigned all=(1u<<q)-1;
                const int shift=((p==0 ? d : p)+q-1)%q;
                masks[j]=((residues<<shift) | (residues>>(q-shift))) & all;
            }
        }
        return true;
    }

    bool has_family(int off) const {
        return m==13 && window[off]==0 && window[off+1]==10 &&
            window[off+2]==12 && window[off+3]==0 && window[off+4]==10;
    }

    void walk(int k, const Lift& lift, const std::vector<Masks>& patterns) {
        if (k>0) {
            ++counts[k];
            if(patterns.empty()) ++rejected[k];
        }
        if (k==depth) {
            const bool family=has_family(0) || has_family(1);
            if(family) {
                ++explained;
                assert(patterns.empty());
            }
            if(patterns.empty()) {
                if(!family) ++unexplained;
                std::cout<<"excluded";
                for(int r:window) std::cout<<' '<<r;
                std::cout<<'\n';
            } else if(witness.run()) {
                ++verified;
            } else {
                ++unresolved;
                std::cout<<"unresolved";
                for(int r:window) std::cout<<' '<<r;
                std::cout<<'\n';
            }
            return;
        }
        std::array<Lift,13> next{};
        for(int r=window[k]; r<M; r+=m)
            if(lift[r]) for(int v:outgoing[r]) next[v%m].set(v);
        for(int r=0; r<m; ++r) {
            if(next[r].none()) continue;
            const int d=(r-window[k]+1+m)%m;
            std::vector<Masks> children;
            const auto add=[&](int p){
                for(auto masks:patterns) if(extend(masks,p,d)) children.push_back(masks);
            };
            for(int p:primes) if(p<=m && p%m==d) add(p);
            if(d!=0) add(0); // Both tested moduli are prime.
            window[k+1]=r;
            walk(k+1,next[r],children);
        }
    }

    void run() {
        for(int r=0; r<m; ++r) {
            window[0]=r;
            Lift lift;
            for(int v=r; v<M; v+=m) if(!outgoing[v].empty()) lift.set(v);
            Masks start{};
            for(unsigned j=0;j<primes.size() && primes[j]<=m;++j) {
                const int q=primes[j];
                start[j]=(q==m) ? (1u<<r) : ((1u<<q)-1);
                if(q==3) start[j] &= 5;
            }
            walk(0,lift,{start});
            std::cout<<"m="<<m<<" start="<<r<<" checked="<<verified
                     <<" unresolved="<<unresolved<<std::endl;
        }
        for(int k=1;k<=depth;++k)
            std::cout<<"m="<<m<<" k="<<k<<" projected="<<counts[k]
                     <<" exact_test_excluded="<<rejected[k]<<'\n';
        std::cout<<"m="<<m<<" explained="<<explained
                 <<" excluded windows not explained: "<<unexplained<<'\n';
        std::cout<<"m="<<m<<" realised="<<verified<<" excluded="<<rejected[depth]
                 <<" unresolved="<<unresolved<<" largest_witness_digits="<<witness.digits<<std::endl;
        assert(verified+rejected[depth]+unresolved==counts[depth]);
        assert(unresolved==0);
        assert(counts[depth]==(m==11 ? 781582 : 2461885));
        assert(explained==(m==11 ? 0 : 12) && unexplained==0);
    }
};

int main(int argc,char** argv) {
#ifdef NDEBUG
#error T-0046 requires assertions
#endif
    assert(argc==2 || argc==3);
    const std::string modulus=argv[1];
    assert(modulus=="11" || modulus=="13");
    assert(argc==2 || std::string(argv[2])=="--wrong");
    Counter(std::stoi(modulus), argc==3).run();
    std::cout<<"T-0046: all assertions passed"<<std::endl;
}
