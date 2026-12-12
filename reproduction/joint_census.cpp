// Complete joint-law census for Paper II. C++17, standard library only.
// Input: one or more prime arguments in [7,61]. Output: ordered JSON array.
// No input tables or prerecorded answers are used.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Id = std::uint32_t;
using Edges = std::array<Id,12>;
using List = std::vector<Id>;
constexpr Id stop = 1u << 31;
constexpr const char* words[] = {
    "ABC","ACB","BAC","BCA","CAB","CBA","cba","bca","cab","acb","bac","abc"
};

struct Chart {
    int p;
    Id size;
    std::vector<int> inv;
    explicit Chart(int prime) : p(prime), size(p*p*(p-2)), inv(p) {
        for (int i=1;i<p;++i)
            for (int j=1;j<p;++j) if (i*j%p==1) inv[i]=j;
    }
    int mod(int n) const { int r=n%p; return r<0 ? r+p : r; }

    // Index order is (k,y,u,v), with v varying fastest.
    Id index(int k,int y,int u,int v) const {
        return k*size + ((y-2)*p+u)*p+v;
    }
    Id step_word(int k,int y,int u,int v,const char* word) const {
        int q[3]={0,1,y}, mom[3]={u,v,-u-v};
        for (int t=0;t<3;++t) {
            const bool undo=word[t]>='a';
            const int i=word[t]-(undo?'a':'A'), j=(i+1)%3;
            if (undo) {
                q[i]=mod(q[i]-mom[i]);
                q[j]=mod(q[j]-mom[j]);
            }
            const int kick=(undo?-k:k)*(q[j]-q[i]);
            mom[i]=mod(mom[i]+kick);
            mom[j]=mod(mom[j]-kick);
            if (!undo) {
                q[i]=mod(q[i]+mom[i]);
                q[j]=mod(q[j]+mom[j]);
            }
            // The high bit distinguishes terminal tags from normalized successors.
            const int mask=(q[0]==q[1])+2*(q[1]==q[2])+4*(q[2]==q[0]);
            if (mask) return stop | Id(16*(t+1)+mask);
        }
        const int a=inv[mod(q[1]-q[0])];
        return index(k,mod(a*(q[2]-q[0])),mod(a*mom[0]),mod(a*mom[1]));
    }
};

struct Census {
    Chart chart;
    Id count;
    std::vector<Edges> graph;
    List colour, multiplicity, rounds;
    std::vector<unsigned char> live;
    Id viabilityRounds=0;

    explicit Census(int p) : chart(p), count(chart.size*p), graph(count),
        colour(count,0), multiplicity(1,count), live(count,0) {
        for (int k=0;k<p;++k) for (int y=2;y<p;++y)
            for (int u=0;u<p;++u) for (int v=0;v<p;++v) {
                auto& row=graph[chart.index(k,y,u,v)];
                for (int w=0;w<12;++w) row[w]=chart.step_word(k,y,u,v,words[w]);
            }
        for (Id i=0;i<count;++i) for (int w=0;w<12;++w) {
            Id j=graph[i][w];
            if (j&stop) continue;
            if (j>=count || j/chart.size!=i/chart.size || graph[j][(w+6)%12]!=i)
                throw std::runtime_error("inverse edge failed");
        }
    }

    // A successful inverse word gives the unique predecessor for that label.
    // Delete one whole layer at a time and count the final unchanged round.
    void viability() {
        List dead;
        for (Id i=0;i<count;++i) {
            for (int w=0;w<6;++w) if (!(graph[i][w]&stop)) ++live[i];
            if (!live[i]) dead.push_back(i);
        }
        ++viabilityRounds;
        while (!dead.empty()) {
            List next;
            for (Id i:dead) for (int w=6;w<12;++w) {
                Id j=graph[i][w];
                if (!(j&stop) && live[j] && --live[j]==0) next.push_back(j);
            }
            dead.swap(next);
            ++viabilityRounds;
        }
    }

    Id token(Id edge) const { return (edge&stop) ? edge : colour[edge]; }
    bool equal(Id i,Id j) const {
        if (colour[i]!=colour[j]) return false;
        for (int w=0;w<12;++w)
            if (token(graph[i][w])!=token(graph[j][w])) return false;
        return true;
    }
    void refine() {
        List next(count), sizes;
        sizes.reserve(count);
        Id pending=count;
        for (;;) {
            Id capacity=2;
            while (capacity<2*pending) capacity*=2;
            List table(capacity,count);
            sizes.clear();
            for (Id i=0;i<count;++i) {
                // Refinement retains the previous colour. Singletons cannot merge.
                // All new labels, including these, follow first occurrence order.
                if (multiplicity[colour[i]]==1) {
                    next[i]=Id(sizes.size());
                    sizes.push_back(1);
                    continue;
                }
                std::uint64_t h=colour[i]+1;
                for (Id edge:graph[i]) h=h*1000003ULL+token(edge);
                h^=h>>29;
                h*=0x9e3779b97f4a7c15ULL;
                Id slot=Id(h^(h>>32))&(capacity-1);
                // Hash collisions are resolved by the full thirteen-component test.
                while (table[slot]!=count && !equal(i,table[slot]))
                    slot=(slot+1)&(capacity-1);
                if (table[slot]==count) {
                    table[slot]=i;
                    next[i]=Id(sizes.size());
                    sizes.push_back(1);
                } else {
                    next[i]=next[table[slot]];
                    ++sizes[next[i]];
                }
            }
            bool stable=sizes.size()==multiplicity.size();
            colour.swap(next);
            multiplicity.swap(sizes);
            rounds.push_back(Id(multiplicity.size()));
            if (stable) return;
            pending=count-Id(std::count(multiplicity.begin(),multiplicity.end(),1u));
        }
    }

    void report(std::ostream& out) const {
        const int p=chart.p;
        const Id classes=Id(multiplicity.size());
        // Sorted law blocks make the first and last represented laws sufficient.
        List law(classes,p);
        Id ambiguousClasses=0, mixed=0, largest=0;
        for (Id i=0;i<count;++i) {
            Id& seen=law[colour[i]];
            const Id k=i/chart.size;
            if (seen==Id(p)) seen=k;
            else if (seen!=k) seen=p+1;
        }
        for (Id c=0;c<classes;++c) {
            ambiguousClasses+=multiplicity[c]>1;
            mixed+=law[c]>Id(p);
            largest=std::max(largest,multiplicity[c]);
        }
        using Totals=std::array<Id,8>;
        std::vector<Totals> per(p,Totals{});
        Totals sums{};
        std::vector<std::array<Id,8>> examples;
        std::vector<unsigned char> used(classes,0);
        Id fnv=2166136261u;
        for (Id i=0;i<count;++i) {
            const Id c=colour[i],k=i/chart.size,r=i%chart.size;
            const Id a=multiplicity[c]>1,x=law[c]>Id(p),v=live[i]!=0;
            const Totals row={1,v,1-a,1-x,a,x,v*a,v*x};
            for (int j=0;j<8;++j) per[k][j]+=row[j];
            fnv=(fnv^c)*16777619u;
            if (a && examples.size()<256 && used[c]<8) {
                ++used[c];
                examples.push_back({c,k,2+r/p/p,r/p%p,r%p,v,multiplicity[c],x});
            }
        }
        for (const auto& row:per) for (int j=0;j<8;++j) sums[j]+=row[j];
        out<<"{\"n\":"<<p<<",\"states\":"<<count<<",\"viable\":"<<sums[1]
           <<",\"jointUnique\":"<<sums[2]<<",\"jointAmbiguous\":"<<sums[4]
           <<",\"lawUnique\":"<<sums[3]<<",\"crossLawStates\":"<<sums[5]
           <<",\"ambiguousViable\":"<<sums[6]<<",\"crossLawViable\":"<<sums[7]
           <<",\"classes\":"<<classes<<",\"ambiguousClasses\":"<<ambiguousClasses
           <<",\"crossLawClasses\":"<<mixed<<",\"largestClass\":"<<largest
           <<",\"refinementRounds\":"<<rounds.size()<<",\"viabilityRounds\":"<<viabilityRounds
           <<",\"inverseErrors\":0,\"partitionFNV32\":"<<fnv<<",\"rounds\":[";
        for (std::size_t i=0;i<rounds.size();++i) out<<(i?",":"")<<rounds[i];
        out<<"],\"perK\":[";
        const char* metrics[]={"states","viable","joint_unique","law_unique",
            "joint_ambiguous","cross_law","ambiguous_viable","cross_law_viable"};
        for (int k=0;k<p;++k) {
            out<<(k?",":"")<<"{\"k\":"<<k;
            for (int j=0;j<8;++j) out<<",\""<<metrics[j]<<"\":"<<per[k][j];
            out<<"}";
        }
        out<<"],\"ambiguousExamples\":[";
        const char* fields[]={"classId","k","y","u","v","viable","classSize","crossLaw"};
        for (std::size_t i=0;i<examples.size();++i) {
            out<<(i?",":"")<<"{";
            for (int j=0;j<8;++j) out<<(j?",":"")<<"\""<<fields[j]<<"\":"<<examples[i][j];
            out<<"}";
        }
        out<<"],\"exampleLimit\":\"at most 8 members per class, 256 total; examples are not a complete class list\"}";
    }
};
}

int main(int argc,char** argv) {
    try {
        if (argc<2) throw std::invalid_argument("usage: joint_census 17 31 [43 61]");
        std::cout<<'[';
        for (int i=1;i<argc;++i) {
            std::size_t len=0;
            const int p=std::stoi(argv[i],&len);
            if (len!=std::string(argv[i]).size() || p<7 || p>61)
                throw std::invalid_argument("expected a prime in [7,61]");
            for (int d=2;d*d<=p;++d) if (p%d==0) throw std::invalid_argument("nonprime argument");
            Census result(p);
            result.viability();
            result.refine();
            if (i>1) std::cout<<',';
            result.report(std::cout);
        }
        std::cout<<']';
        return std::cout ? 0 : 1;
    } catch (const std::exception& e) {
        std::cerr<<e.what()<<'\n';
        return 1;
    }
}
