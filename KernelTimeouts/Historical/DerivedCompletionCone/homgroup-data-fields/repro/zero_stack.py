from dt import *
F,E,K,T=load("out/o_none.trace.2")
hs=[i for i in F if hd(F,i)=="Preadditive.homGroup"]
print("homGroup frames",[(i,E[i]) for i in hs])
own=lambda i:E[i]-sum(E[k] for k in K[i])
print("header sample",F[1])
def stack(i):
    r=[]
    while i in F: r.append(i); i=int(F[i][2])
    return r[::-1]
n=[i for i in hs if i!=1 and hs[0]!=i][:1]
for i in n:
    for d,j in enumerate(stack(i)): print(d,j,F[j][3],"P" if F[j][4]=="1" else "-",S(F[j][5]),"|",S(F[j][6]),E[j],own(j))
    print("children of nested"); 
    st=[(i,0)]
    while st:
        j,d=st.pop()
        if d<=6 and E[j]>300: print("  "*d,j,"P" if F[j][4]=="1" else "-",S(F[j][5]),"|",S(F[j][6]),E[j])
        if d<6 and F[j][4]!="1": st+=[(k,d+1) for k in reversed(K[j])]
