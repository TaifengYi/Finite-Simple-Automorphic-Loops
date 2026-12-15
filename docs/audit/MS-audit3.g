# Independent checks of the order-four classes on pp. 42–43.
# Invoke with gap -q -x 72 MS-audit3.g < /dev/null
if LoadPackage("ctbllib") <> true then Error("missing package"); fi;
Print("GAP ",GAPInfo.Version," CTblLib ",PackageInfo("ctbllib")[1].Version,"\n");
(function()
local t,ords,i,orders4,nonreal,sq,inv,cubes;
for i in ["2F4(2)'.2","F4(2)"] do
  t:=CharacterTable(i);
  ords:=OrdersClassRepresentatives(t);
  orders4:=Positions(ords,4);
  inv:=InverseClasses(t);
  cubes:=PowerMap(t,3);
  if cubes{orders4}<>inv{orders4} then Error("inverse map differs"); fi;
  nonreal:=Filtered(orders4,k->inv[k]<>k);
  sq:=PowerMap(t,2);
  Print(i,"\nOrder-four classes ",orders4,"\nNonreal classes ",nonreal,
        "\nInverses ",inv{nonreal},"\nSquares ",sq{nonreal},"\n");
  if i="F4(2)" then
    if orders4<>[9..23] or nonreal<>[] then Error("wrong F4 class data"); fi;
  elif nonreal<>[18,19] or inv{nonreal}<>[19,18] or sq{nonreal}<>[2,2] then
    Error("wrong 2F4 class data");
  fi;
od;
Print("Order-four data match\n");
end)();
