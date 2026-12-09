/* Count and save the sixteen exterior triples around an eight-cycle root. */
#include <assert.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define N 8
#define GROUP 16
#define RECORD_LIMIT 4000000

typedef struct { int v[3], p[3]; } Triple;
typedef uint64_t Count;

static int bits[256], lowbit[256], masks[56], nmasks, image[GROUP][256];
static Triple triple[256];
static int with_two_edges[N], special[N], with_one_edge[N][4], none_edge[N];
static int degree[N], room[N*N], usage[256], anchor_group[GROUP], nanchor;
static int anchor_digits[N];
static int anchor_weight;
static Count raw, canonical, labelled_by_orbits, anchor_vectors, anchor_classes, stored;
static FILE *designs;

static int pair_id(int i, int j) { return i < j ? N*i+j : N*j+i; }
static int distance(int a, int b) {
    int diff = abs(a-b);
    return diff <= N/2 ? diff : N-diff;
}

static void setup(void) {
    int choices[N] = {0};
    for (int m=1; m<256; ++m) {
        bits[m] = bits[m>>1] + (m&1);
        lowbit[m] = (m&1) ? 0 : 1+lowbit[m>>1];
    }
    for (int i=0; i<N; ++i) {
        with_two_edges[i] = (1<<i) | (1<<((i+1)%8)) | (1<<((i+2)%8));
        special[i] = (1<<i) | (1<<((i+2)%8)) | (1<<((i+5)%8));
        none_edge[i] = (i%2 ? 170 : 85) ^ (1<<i);
        for (int j=i+1; j<N; ++j) {
            int d = distance(i,j);
            room[pair_id(i,j)] = d==1 ? 1 : (d==2 ? 2 : 3);
        }
    }
    for (int m=0; m<256; ++m) if (bits[m]==3) {
        Triple *t = &triple[m];
        int k=0, neighbor_edges=0, first=-1;
        masks[nmasks++] = m;
        for (int i=0; i<N; ++i) if (m & (1<<i)) {
            t->v[k++] = i;
            if (m & (1<<((i+1)%8))) { ++neighbor_edges; first=i; }
        }
        t->p[0]=pair_id(t->v[0],t->v[1]);
        t->p[1]=pair_id(t->v[0],t->v[2]);
        t->p[2]=pair_id(t->v[1],t->v[2]);
        if (neighbor_edges==1) {
            assert(choices[first]<4);
            with_one_edge[first][choices[first]++] = m;
        }
        for (int p=0; p<GROUP; ++p) {
            int dest=0;
            for (int i=0; i<3; ++i) {
                int v = t->v[i];
                dest |= 1 << ((8 + p/2 + (p%2 ? v : -v))%8);
            }
            image[p][m]=dest;
        }
    }
    assert(nmasks==56);
    for (int i=0; i<N; ++i) assert(choices[i]==4);
}

static int fits(int m) {
    const Triple *t=&triple[m];
    for (int j=0; j<3; ++j)
        if (degree[t->v[j]]>=6 || room[t->p[j]]<=0) return 0;
    return 1;
}

static void use(int m, int delta) {
    const Triple *t=&triple[m];
    usage[m]+=delta;
    for (int j=0; j<3; ++j) {
        degree[t->v[j]]+=delta;
        room[t->p[j]]-=delta;
    }
}

/* Compare the multiplicity vector to its relabeling. The group contains
   inverses, so using image[p] as the lookup permutation gives the same orbit. */
static int compare_image(int p, int anchors_only) {
    int length = anchors_only ? N : nmasks;
    for (int j=0; j<length; ++j) {
        int m = anchors_only ? special[j] : masks[j];
        int diff = usage[m] - usage[image[p][m]];
        if (diff) return diff;
    }
    return 0;
}

static void record(void) {
    ++raw;
    int stabilizer=0;
    for (int j=0; j<nanchor; ++j) {
        int cmp = compare_image(anchor_group[j],0);
        if (cmp>0) return;
        if (!cmp) ++stabilizer;
    }
    assert(stabilizer>0 && GROUP%stabilizer==0);
    int weight=GROUP/stabilizer;
    ++canonical;
    labelled_by_orbits+=weight;
    if (stored < RECORD_LIMIT) {
        unsigned char bytes[17];
        int k=0;
        bytes[k++]=(unsigned char)weight;
        for (int i=0; i<nmasks; ++i) {
            int m=masks[i];
            for (int j=0; j<usage[m]; ++j) { assert(k<17); bytes[k++]=(unsigned char)m; }
        }
        assert(k==17);
        if (fwrite(bytes,1,sizeof(bytes),designs)!=sizeof(bytes)) { perror("design write"); exit(1); }
        ++stored;
    }
}

static void add_same_parity(void) {
    int residual[N], omitted[N];
    for (int v=0; v<N; ++v) residual[v]=6-degree[v];
    for (int first=0; first<2; ++first) {
        int sum=0;
        for (int u=first; u<N; u+=2) sum+=residual[u];
        if (sum%3) return;
        int total=sum/3;
        for (int u=first; u<N; u+=2) {
            omitted[u]=total-residual[u];
            if (omitted[u]<0) return;
            for (int v=u+2; v<N; v+=2)
                if (residual[u]+residual[v]-total > room[pair_id(u,v)]) return;
        }
    }
    for (int u=0; u<N; ++u) usage[none_edge[u]]=omitted[u];
    record();
    for (int u=0; u<N; ++u) usage[none_edge[u]]=0;
}

static void singles(int available, int nselected) {
    if (nselected>16 || nselected+bits[available]<10) return;
    if (!available || nselected==16) { add_same_parity(); return; }
    int i=lowbit[available];
    available &= available-1;
    singles(available,nselected);
    for (int j=0; j<4; ++j) {
        int m=with_one_edge[i][j];
        if (fits(m)) {
            use(m,1);
            singles(available,nselected+1);
            use(m,-1);
        }
    }
}

static void all_mixed(int total) {
    for (int starts=0; starts<256; ++starts) {
        int next=((starts<<1)&255) | (starts>>7);
        if (starts & next) continue;
        int selected=0, valid=1;
        for (int rest=starts; rest; rest&=rest-1) {
            int i=lowbit[rest];
            if (!fits(with_two_edges[i])) { valid=0; break; }
            use(with_two_edges[i],1);
            selected|=1<<i;
        }
        if (valid) singles(255 ^ (starts|next), total+bits[starts]);
        for (int rest=selected; rest; rest&=rest-1) use(with_two_edges[lowbit[rest]],-1);
    }
}

static void anchor_case(int total) {
    nanchor=0;
    for (int i=0; i<N; ++i) usage[special[i]]=anchor_digits[i];
    int canonical_anchor=1;
    for (int p=0; p<GROUP; ++p) {
        int cmp=compare_image(p,1);
        if (cmp>0) { canonical_anchor=0; break; }
        if (!cmp) anchor_group[nanchor++]=p;
    }
    for (int i=0; i<N; ++i) usage[special[i]]=0;
    if (!canonical_anchor) return;
    assert(nanchor>0 && GROUP%nanchor==0);
    anchor_weight=GROUP/nanchor;
    anchor_vectors+=anchor_weight;
    ++anchor_classes;
    int placed[N]={0}, valid=1;
    for (int i=0; i<N && valid; ++i) {
        for (int k=0; k<anchor_digits[i]; ++k) {
            if (!fits(special[i])) { valid=0; break; }
            use(special[i],1);
            ++placed[i];
        }
    }
    if (valid) {
        Count before_raw=raw, before_weights=labelled_by_orbits;
        all_mixed(total);
        Count fixed=raw-before_raw;
        assert(fixed*anchor_weight == labelled_by_orbits-before_weights);
        raw += fixed*(anchor_weight-1);
    }
    for (int i=0; i<N; ++i) for (int k=0; k<placed[i]; ++k) use(special[i],-1);
}

static void anchors(int i, int left, int total) {
    if (left>2*(N-i)) return;
    if (i==N) { anchor_case(total); return; }
    for (int k=0; k<=2 && k<=left; ++k) {
        anchor_digits[i]=k;
        anchors(i+1,left-k,total);
    }
}

int main(int argc, char **argv) {
    if (argc!=2) { fprintf(stderr,"Pass the output directory.\n"); return 2; }
    setup();
    int order[]={2,3,12,11,10,9,0,1,13,14,15,16,4,5,6,7,8};
    Count vectors=0;
    for (unsigned pos=0; pos<sizeof(order)/sizeof(order[0]); ++pos) {
        int e=order[pos];
        char path[4096];
        int length=snprintf(path,sizeof(path),"%s/designs-%02d.bin",argv[1],e);
        if (length<0 || (size_t)length>=sizeof(path)) return 2;
        designs=fopen(path,"wb");
        if (!designs) { perror("open design file"); return 1; }
        raw=canonical=labelled_by_orbits=anchor_vectors=anchor_classes=stored=0;
        anchors(0,e,e);
        if (fclose(designs)!=0) { perror("flush design file"); return 1; }
        assert(raw==labelled_by_orbits);
        printf("%d %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
               e,anchor_vectors,anchor_classes,raw,canonical,stored);
        fflush(stdout);
        vectors+=anchor_vectors;
    }
    assert(vectors==6561);
    return 0;
}
