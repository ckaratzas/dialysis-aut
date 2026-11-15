"""disjoint union of two DIMACS graphs; second one randomly relabelled (seed). usage: union.py A B OUT seed"""
import sys, random
def rd(p):
    n=0; E=[]
    for l in open(p):
        t=l.split()
        if t and t[0]=='p': n=int(t[2])
        elif t and t[0]=='e': E.append((int(t[1])-1,int(t[2])-1))
    return n,E
(na,Ea),(nb,Eb)=rd(sys.argv[1]),rd(sys.argv[2]); r=random.Random(int(sys.argv[4])); pi=list(range(nb)); r.shuffle(pi)
E=Ea+[(na+pi[a],na+pi[b]) for a,b in Eb]; r.shuffle(E)
with open(sys.argv[3],'w') as f:
    f.write(f"p edge {na+nb} {len(E)}\n"); f.writelines(f"e {a+1} {b+1}\n" for a,b in E)
