/* Exhaust the six-regular exterior graph for a fixed eight-cycle incidence design. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define T 16
#define S 8
#define ROWS 8008
#define WORDS ((ROWS+63)/64)
#define DOMAIN 5005
#define NODE_LIMIT 16000

static int pop[1<<T], nrows;
static uint16_t rows[ROWS], choices[T+1][T][DOMAIN], selected[T];
static int nchoices[T+1][T], pair_cap[T][T], nodes;
static uint64_t absent[T][WORDS], *intersection_cache[1<<T];
static unsigned char trace[NODE_LIMIT], groups[T];

static void setup(void) {
    for (int m=0; m<(1<<T); ++m) {
        if (m) pop[m]=pop[m>>1]+(m&1);
        if (pop[m]!=6) continue;
        assert(nrows<ROWS);
        int k=nrows++;
        rows[k]=(uint16_t)m;
        for (int i=0; i<T; ++i) if (!(m&(1<<i)))
            absent[i][k>>6] |= UINT64_C(1)<<(k&63);
    }
    assert(nrows==ROWS);
}

/* Bit k is set iff row k has at most cap neighbors in the specified S-column. */
static uint64_t *intersection_bound(int column, int cap) {
    assert(pop[column]==6 && cap>=0 && cap<=4);
    uint64_t *table=intersection_cache[column];
    if (!table) {
        table=(uint64_t *)calloc(5*WORDS,sizeof(*table));
        if (!table) { fputs("Memory unavailable for a column table\n",stderr); exit(2); }
        intersection_cache[column]=table;
        for (int k=0; k<nrows; ++k) {
            int hits=pop[column&rows[k]];
            if (hits<=4) table[hits*WORDS+(k>>6)] |= UINT64_C(1)<<(k&63);
        }
        for (int j=1;j<=4;++j) for (int w=0;w<WORDS;++w)
            table[j*WORDS+w] |= table[(j-1)*WORDS+w];
    }
    return table+cap*WORDS;
}

static void domains(void) {
    int columns[S]={0};
    for (int i=0;i<T;++i) for (int s=0;s<S;++s)
        if (groups[i] & (1<<s)) columns[s] |= 1<<i;
    for (int i=0;i<T;++i) {
        uint64_t possible[WORDS];
        memcpy(possible,absent[i],sizeof(possible));
        for (int j=0;j<T;++j) {
            pair_cap[i][j]=4-pop[groups[i]&groups[j]];
            if (j!=i && groups[i]==groups[j])
                for (int w=0;w<WORDS;++w) possible[w] &= absent[j][w];
        }
        for (int s=0;s<S;++s) {
            int cycle=(1<<((s+1)%8)) | (1<<((s+7)%8));
            int cap=4-2*((groups[i]>>s)&1)-pop[groups[i]&cycle];
            const uint64_t *allow=intersection_bound(columns[s],cap);
            for (int w=0;w<WORDS;++w) possible[w] &= allow[w];
        }
        int count=0;
        for (int w=0;w<WORDS;++w) {
            for (uint64_t rest=possible[w];rest;rest&=rest-1) {
                int k=64*w+__builtin_ctzll(rest);
                assert(k<ROWS && count<DOMAIN);
                choices[0][i][count++]=rows[k];
            }
        }
        nchoices[0][i]=count;
    }
}

/* Return -1 on budget exhaustion, 0 on a refutation, 1 on a complete graph.
   One byte records the row to split. Its children are all compatible six-subsets
   in increasing mask order. A row with no remaining six-subset is a leaf. */
static int search(int depth, int left) {
    if (!left) return 1;
    if (nodes==NODE_LIMIT) return -1;
    int best=-1;
    for (int i=0;i<T;++i) if (left & (1<<i)) {
        if (best<0 || nchoices[depth][i]<nchoices[depth][best]) best=i;
    }
    trace[nodes++]=(unsigned char)best;
    int remaining=left ^ (1<<best);
    for (int k=0;k<nchoices[depth][best];++k) {
        uint16_t pivot=choices[depth][best][k];
        selected[best]=pivot;
        for (int j=0;j<T;++j) if (remaining & (1<<j)) {
            int red=(pivot>>j)&1, limit=pair_cap[best][j]-2*red;
            int count=0;
            for (int q=0;q<nchoices[depth][j];++q) {
                uint16_t alternative=choices[depth][j][q];
                if (((alternative>>best)&1)==red && pop[pivot&alternative]<=limit)
                    choices[depth+1][j][count++]=alternative;
            }
            nchoices[depth+1][j]=count;
        }
        int result=search(depth+1,remaining);
        if (result!=0) return result;
    }
    return 0;
}

static FILE *open_at(const char *dir,const char *name,const char *mode) {
    char path[4096];
    int n=snprintf(path,sizeof(path),"%s/%s",dir,name);
    if (n<0 || (size_t)n>=sizeof(path)) exit(2);
    FILE *out=fopen(path,mode);
    if (!out) { perror(path); exit(2); }
    return out;
}

int main(int argc,char **argv) {
    if (argc!=3) { fputs("Pass CATALOGUE and OUTPUT directories.\n",stderr); return 2; }
    setup();
    FILE *manifest=open_at(argv[2],"cases.tsv","w");
    FILE *proof=open_at(argv[2],"trees.bin","wb");
    int order[]={2,12,11,10,3,9,4,8,5,7,6};
    for (unsigned b=0;b<sizeof(order)/sizeof(order[0]);++b) {
        int e=order[b], index=0, excluded=0, unresolved=0;
        char name[64];
        snprintf(name,sizeof(name),"designs-%02d.bin",e);
        FILE *input=open_at(argv[1],name,"rb");
        unsigned char row[17];
        size_t size;
        while ((size=fread(row,1,sizeof(row),input))!=0) {
            if (size!=sizeof(row)) { fputs("Partial input record\n",stderr); return 2; }
            memcpy(groups,row+1,T);
            domains();
            nodes=0;
            int result=search(0,(1<<T)-1);
            long offset=ftell(proof);
            if (offset<0) return 2;
            if (result==0) {
                if (fwrite(trace,1,nodes,proof)!=(size_t)nodes) return 2;
                ++excluded;
            } else if (result<0) {
                ++unresolved;
            } else {
                FILE *solution=open_at(argv[2],"witness-rows.txt","w");
                fprintf(solution,"%d %d",e,index);
                for (int t=0;t<T;++t) fprintf(solution," %u",(unsigned)selected[t]);
                fputc('\n',solution);
                fclose(solution);
            }
            fprintf(manifest,"%d %d %u %d %d %ld\n",e,index,(unsigned)row[0],result,nodes,offset);
            ++index;
            if (result==1 || index%64==0) { fflush(proof); fflush(manifest); }
            if (result==1) { fclose(input); fclose(proof); fclose(manifest); return 0; }
        }
        if (ferror(input)) return 2;
        fclose(input);
        fflush(proof); fflush(manifest);
        printf("E=%d processed=%d excluded=%d unknown=%d\n",e,index,excluded,unresolved);
        fflush(stdout);
    }
    if (fclose(manifest) || fclose(proof)) return 2;
    return 0;
}
