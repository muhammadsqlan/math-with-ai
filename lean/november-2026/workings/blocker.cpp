// Classify dense nine-vertex triple systems without a perfect matching.
// Fix the link of a minimum-degree vertex. The remaining good triples form
// an independent set in a 56-vertex graph of forbidden disjoint pairs.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using Mask=uint64_t;
int pop(Mask x){return __builtin_popcountll(x);}
int first(Mask x){return __builtin_ctzll(x);}
Mask bit(int i){return Mask(1)<<i;}
std::vector<int> triples;
std::array<Mask,56> conflicts;
std::array<Mask,8> through;
std::array<int,8> link_degree;
bool link_edge[256]{};
int link_count, target;
uint64_t nodes=0, candidates=0;
std::ofstream* survivors;

void test(Mask selected){
    std::vector<int> bad;
    for(int t=0;t<56;t++) if(!(selected&bit(t)))bad.push_back(triples[t]);
    for(int i=0;i<8;i++)for(int j=0;j<i;j++){
        int pair=(1<<i)|(1<<j);
        if(!link_edge[pair])bad.push_back(256|pair);
    }
    // A seven-point set supports at most seven root fans of three bad
    // triples each, plus one more fan of three and three arbitrary triples.
    for(int i=0;i<9;i++)for(int j=0;j<i;j++){
        int excluded=(1<<i)|(1<<j), contained=0;
        for(int triple:bad)if(!(triple&excluded)) contained++;
        if(contained>27)return;
    }
    candidates++;
    *survivors<<bad.size();
    for(int triple:bad) *survivors<<' '<<triple;
    *survivors<<'\n';
}

// selected is already independent. Possible extensions lie in avail.
// Branch on a vertex and include it, or exclude it.
void explore(Mask selected,Mask avail){
    nodes++;
    int need=target-pop(selected);
    if(pop(avail)<need)return;
    int over16=28-link_count>16;
    for(int i=0;i<8;i++){
        int good=link_degree[i]+pop((selected|avail)&through[i]);
        if(good<link_count || good<9)return;
        if(good<12 && ++over16>1)return;
    }
    int pivot=-1, md=0;
    Mask unmatched=avail;
    int matching=0;
    for(Mask tmp=avail;tmp;tmp&=tmp-1){
        int i=first(tmp);
        Mask adj=conflicts[i]&avail;
        int degree=pop(adj);
        if(degree>md){md=degree;pivot=i;}
        if((unmatched&bit(i)) && (adj&unmatched)){
            unmatched &= ~(bit(i)|bit(first(adj&unmatched)));
            matching++;
        }
    }
    if(pop(avail)-matching<need)return;
    if(!md){test(selected|avail);return;}
    explore(selected|bit(pivot),avail&~(bit(pivot)|conflicts[pivot]));
    explore(selected,avail&~bit(pivot));
}

int main(int argc,char**argv){
    if(argc!=3)return 2;
    std::ifstream in(argv[1]);std::ofstream out(argv[2],std::ios::app);survivors=&out;
    if(!in||!out)return 2;
    for(int i=0;i<256;i++)if(pop(i)==3)triples.push_back(i);
    for(int t=0;t<56;t++)for(int v=0;v<8;v++)if(triples[t]&(1<<v))through[v]|=bit(t);
    int graphs=0,examined=0; std::string s;
    while(std::getline(in,s)){
        if(s.size()!=6||s[0]!='G')return 3;
        graphs++;
        link_count=0;link_degree.fill(0);
        int k=0;
        for(int i=1;i<8;i++)for(int j=0;j<i;j++,k++){
            bool yes=((s[1+k/6]-63)>>(5-k%6))&1;
            link_edge[(1<<i)|(1<<j)]=yes;
            if(yes){link_count++;link_degree[i]++;link_degree[j]++;}
        }
        if(link_count<9 || link_count>18)continue;
        examined++;target=49-link_count;
        conflicts.fill(0);
        for(int a=0;a<56;a++)for(int b=0;b<a;b++)
            if(!(triples[a]&triples[b]) && link_edge[255^(triples[a]|triples[b])]){
                conflicts[a]|=bit(b);conflicts[b]|=bit(a);
            }
        explore(0,bit(56)-1);
    }
    std::cout<<"link classes "<<graphs<<", examined "<<examined<<", nodes "<<nodes
             <<", survivors "<<candidates<<"\n";
}
