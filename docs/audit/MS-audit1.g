# Independent checks of the ordinary character table calculations on pp. 16–18 and 56–58.
# Invoke with gap -q -x 72 MS-audit1.g < /dev/null
if LoadPackage("ctbllib") <> true then Error("missing package"); fi;
Print("GAP ",GAPInfo.Version," CTblLib ",PackageInfo("ctbllib")[1].Version,"\n");
(function()
local outerInvolutions,inventory,row,simple,full,entries,t,m,idx,actual,checkPair,d,h,j;
outerInvolutions := function(t)
  local degrees, chi, orders, ids;
  degrees := Filtered(Irr(t), chi->chi[1]=1 and chi<>TrivialCharacter(t));
  if Length(degrees)<>1 then Error("unexpected sign characters"); fi;
  chi:=degrees[1];
  orders:=OrdersClassRepresentatives(t);
  ids:=Filtered([1..Length(orders)], i->orders[i]=2 and chi[i]=-1);
  return List(ids, i->[i, ClassNames(t)[i], SizesCentralizers(t)[i]/2, SizesConjugacyClasses(t)[i]]);
end;
inventory := [
 ["M12",[[13,"2c",120,792]]],
 ["M22",[[12,"2b",1344,330],[13,"2c",320,1386]]],
 ["J2",[[17,"2c",336,1800]]],
 ["J3",[[18,"2b",2448,20520]]],
 ["HS",[[22,"2c",40320,1100],[23,"2d",1920,23100]]],
 ["McL",[[20,"2b",7920,113400]]],
 ["He",[[27,"2c",15120,266560]]],
 ["Suz",[[38,"2c",1209600,370656],[39,"2d",190080,2358720]]],
 ["ON",[[26,"2b",175560,2624832]]],
 ["HN",[[45,"2c",3628800,75240000]]],
 ["Fi22",[[60,"2d",1045094400,61776],[61,"2e",3317760,19459440],[62,"2f",2903040,22239360]]],
 ["Fi24'",[[98,"2c",4089470473293004800,306936],[99,"2d",220723937280,5686767482760]]],
 ["2F4(2)'",[]]];
for row in inventory do
  simple := CharacterTable(row[1]);;
  full := CharacterTable(Concatenation(row[1], ".2"));;
  entries := outerInvolutions(full);;
  Print(row[1]," ",entries,"\n");
  if Size(full) <> 2*Size(simple) or entries<>row[2] then Error(row); fi;
od;
Print("Inventory matches\n");
for row in [
 ["He",3,27,4,29,30],
 ["ON",5,26,6,31,32],
 ["HN",3,45,4,49,50],
 ["Fi24'",13,98,50,156,157],
 ["Fi24'",3,99,5,106,109]
] do
  t:=CharacterTable(Concatenation(row[1],".2"));;
  m:=row[2];;
  idx:=row{[5,6]};;
  actual := List(idx,i->[OrdersClassRepresentatives(t)[i],PowerMap(t,m)[i],PowerMap(t,2)[i]]);;
  Print("Power ",row[1]," ",idx," ",actual,"\n");
  if idx[1]=idx[2] or not ForAll(actual,c->c=[2*m,row[3],row[4]]) then Error(row); fi;
od;
Print("Power matches\n");
checkPair := function(t,d,b,h)
  local n;
  n:=ClassMultiplicationCoefficient(t,d,b,h);
  if n<>SizesConjugacyClasses(t)[d]*SizesConjugacyClasses(t)[b]/Size(t)*Sum(Irr(t),chi->chi[d]*chi[b]*chi[h]/chi[1]) then Error("character calculation differs"); fi;
  return n;
end;
for row in [
 ["HS.2","2d","2a","2c","2d",40,260],
 ["Suz.2","2c","2b","2c","2d",240,336],
 ["Suz.2","2d","2b","2c","2d",336,672],
 ["Fi22.2","2d","2b","2d","2e",80,576],
 ["Fi22.2","2e","2b","2d","2e",576,26352],
 ["Fi22.2","2f","2a","2d","2e",6336,399168]
] do
  t:=CharacterTable(row[1]);;
  idx:=List(row{[2..5]},c->Position(ClassNames(t),c));;
  actual:=List([3,4],k->checkPair(t,idx[1],idx[k],idx[2]));;
  Print("Product ",row[1]," ",idx," ",actual,"\n");
  if actual<>row{[6,7]} then Error(row); fi;
od;
Print("Product matches\n");
for row in [["J3",120,90],["McL",840,384]] do
  simple:=CharacterTable(row[1]);;
  full:=CharacterTable(Concatenation(row[1],".2"));;
  d:=outerInvolutions(full)[1][1];;
  h:=Position(ClassNames(simple),"2a");;
  j:=GetFusionMap(simple,full)[h];;
  actual:=[checkPair(full,d,d,j),Sum(Filtered(Irr(simple),chi->chi[h]>0),chi->chi[h])];;
  Print("Bound ",row[1]," ",[d,h,j]," ",actual,"\n");
  if j<>2 or actual<>row{[2,3]} then Error(row); fi;
od;
Print("Bounds match\n");
end)();
