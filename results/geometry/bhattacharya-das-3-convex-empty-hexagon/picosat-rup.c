#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "picosat.h"
int main(int argc,char **argv) {
 if(argc!=3)return 1;
 FILE *f=fopen(argv[1],"r"); if(!f)return 2;
 char header[100]; int nv,nc,v,seen=0;
 if(!fgets(header,sizeof(header),f)||sscanf(header,"p cnf %d %d",&nv,&nc)!=2) return 3;
 PicoSAT *p=picosat_init();
 if(!picosat_enable_trace_generation(p)) return 4;
 while(fscanf(f,"%d",&v)==1) {
  if(v>nv||v< -nv)return 5;
  picosat_add(p,v);
  if(v==0)seen++;
 }
 if(seen!=nc||!feof(f))return 6;
 fclose(f);
 int r=picosat_sat(p,-1);
 printf("PicoSAT 965: %d variables, %d clauses, status %d\n",nv,seen,r);
 if(r!=PICOSAT_UNSATISFIABLE) return 7;
 FILE *o=fopen(argv[2],"w"); if(!o)return 8;
 picosat_write_rup_trace(p,o);
 fclose(o);picosat_reset(p);
 return 0;
}
