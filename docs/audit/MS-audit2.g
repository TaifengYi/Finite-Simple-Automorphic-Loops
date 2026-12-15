# Independent finite checks for pp. 21-36 of Group_theory (1).pdf
# Invoke with gap -q -x 72 MS-audit2.g < /dev/null
if LoadPackage("ctbllib") <> true then Error("missing package"); fi;
Print("GAP ",GAPInfo.Version," CTblLib ",PackageInfo("ctbllib")[1].Version,"\n");
(function()
local a4, s4, classes, vals, t, name, fours, inv, nreal, signs, outer, ids, index, q;
a4:=AlternatingGroup(4); s4:=SymmetricGroup(4);
classes:=List([(1,2)(3,4),(1,2)],x->AsList(ConjugacyClass(a4,x)));
if List(classes,Length)<>[3,6] then Error("A4 class sizes"); fi;
if not ForAll(classes[1],x->ForAll(classes[1],y->x*y=y*x)) then Error("A4 commute"); fi;
if not ForAll(s4,g->ForAny(classes[2],e->Intersection(MovedPoints(e),MovedPoints(e^g))<>[]))
then Error("A4 disjointness"); fi;
Print("p. 22 two A4 classes and disjointness check passed\n");
if Size(CharacterTable("L3(4)"))/Size(CharacterTable("L3(2)"))<>120
then Error("PSL3(4) index"); fi;
Print("p. 23 PSL3(4) subfield index = 120\n");
vals:=[];
for name in ["L3(4).2_1","L3(4).2_2","L3(4).2_3","U4(2).2"] do
  t:=CharacterTable(name);
  signs:=Filtered(Irr(t),c->c[1]=1 and c<>TrivialCharacter(t));
  if Length(signs)<>1 then Error("unexpected number of signs"); fi;
  ids:=Positions(OrdersClassRepresentatives(t),2);
  outer:=Filtered(ids,i->signs[1][i]=-1);
  index:=SizesConjugacyClasses(t){outer};
  Print(name," outer involution class sizes ",index,"\n");
  if name="U4(2).2" then
    if Length(index)<>2 or Minimum(index)>36 or Maximum(index)>2160
    then Error("PSU4(2) outer class index bound"); fi;
  else
    Append(vals,index);
  fi;
od;
if Set(vals)<>[120,280,336] then Error("PSL3(4) class size discrepancy"); fi;
for name in ["Sz(8)","Sz(32)","S4(8)"] do
  t:=CharacterTable(name);
  fours:=Positions(OrdersClassRepresentatives(t),4);
  inv:=InverseClasses(t);
  nreal:=Filtered(fours,k->inv[k]<>k);
  Print(name," order 4 classes ",fours," nonreal ",nreal,
    " inverses ",inv{nreal},"\n");
  if name="S4(8)" then
    if nreal<>[] then Error("symplectic inverse classes"); fi;
  else
    if nreal<>fours or Length(fours)<>2 then Error("Suzuki inverse classes"); fi;
  fi;
od;
Print("All checks passed\n");
end)();
