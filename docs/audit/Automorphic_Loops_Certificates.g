# Reconstructed companion for Appendix D of Yi Taifeng,
# Finite simple automorphic loops and local descent (pp. 56-58).
# Copyright 2026 Yi Taifeng. Licensed under Apache-2.0.
#
# The original companion was absent from the supplied material. This
# implementation reconstructs the printed tests and checks every row,
# including all twelve extensions and the Tits group. Keep it separate
# from MS-audit1.g, which uses an independent method for the products.
# Run with gap -q -x 72 Automorphic_Loops_Certificates.g < /dev/null

if LoadPackage("ctbllib") <> true then
    Print("CTblLib is required.\n");
    QUIT_GAP(1);
fi;

(function()
  local check, outer, pairs, inventory, powers, products, bounds, r, row,
        t, a, m, d, h, b, o, z, actual, expected, tested, all, name,
        fixed, upper, mark;

  check := function(condition, record)
    if condition <> true then
      Print("FAILED ", record, "\n");
      QUIT_GAP(1);
    fi;
  end;
  Print("Reconstructed Appendix D certificates\nGAP ", GAPInfo.Version,
        " CTblLib ", PackageInfo("ctbllib")[1].Version, "\n");

  outer := function(A)
    local eps, orders, c, cols;
    eps := Filtered(Irr(A), v -> v[1] = 1 and v <> TrivialCharacter(A));
    check(Length(eps) = 1, ["sign", Identifier(A)]);
    orders := OrdersClassRepresentatives(A);
    c := SizesCentralizers(A);
    cols := Filtered([1..Length(orders)],
                     j -> orders[j] = 2 and eps[1][j] = -1);
    return List(cols, j -> [j, ClassNames(A)[j], c[j]/2, c[1]/c[j]]);
  end;

  # Ordinary column, ATLAS name, centralizer in T, index, test.
  inventory := [
    ["M12",  [[13,"2c",120,792,"order"]]],
    ["M22",  [[12,"2b",1344,330,"order"],[13,"2c",320,1386,"order"]]],
    ["J2",   [[17,"2c",336,1800,"order"]]],
    ["J3",   [[18,"2b",2448,20520,"character"]]],
    ["HS",   [[22,"2c",40320,1100,"order"],[23,"2d",1920,23100,"product"]]],
    ["McL",  [[20,"2b",7920,113400,"character"]]],
    ["He",   [[27,"2c",15120,266560,"power"]]],
    ["Suz",  [[38,"2c",1209600,370656,"product"],
              [39,"2d",190080,2358720,"product"]]],
    ["ON",   [[26,"2b",175560,2624832,"power"]]],
    ["HN",   [[45,"2c",3628800,75240000,"power"]]],
    ["Fi22", [[60,"2d",1045094400,61776,"product"],
              [61,"2e",3317760,19459440,"product"],
              [62,"2f",2903040,22239360,"product"]]],
    ["Fi24'",[[98,"2c",4089470473293004800,306936,"power"],
              [99,"2d",220723937280,5686767482760,"power"]]]
  ];
  all := [];
  tested := [];
  mark := function(T, pos, test)
    local key;
    key := [T,pos,test];
    check(not key in tested, ["duplicate",key]);
    Add(tested,key);
  end;
  for row in inventory do
    name := row[1];
    t := CharacterTable(name);
    a := CharacterTable(Concatenation(name, ".2"));
    check(Size(a) = 2 * Size(t), [name,"extension size"]);
    expected := List(row[2], x -> x{[1..4]});
    actual := outer(a);
    check(actual = expected, [name,expected,actual]);
    for r in row[2] do
      Add(all,[name,r[1],r[5]]);
      check(r[3]*r[4] = Size(t), r);
      check((r[4] < 2500) = (r[5] = "order"), r);
      if r[4] < 2500 then mark(name,r[1],"order"); fi;
    od;
    Print(name, " ", actual, "\n");
  od;
  check(Length(all) = 18 and Length(tested) = 5, "inventory counts");
  check(outer(CharacterTable("2F4(2)'.2")) = [], "Tits extension");
  check(Size(CharacterTable("Fi24'")) =
        2^21 * 3^16 * 5^2 * 7^3 * 11 * 13 * 17 * 23 * 29, "Fi24' order");
  Print("All indices, five small degrees and the Tits test agree.\n");

  # Two distinct witnesses, same square and same odd power.
  powers := [
    ["He",3,27,4,29,30], ["ON",5,26,6,31,32], ["HN",3,45,4,49,50],
    ["Fi24'",13,98,50,156,157], ["Fi24'",3,99,5,106,109]
  ];
  for r in powers do
    a := CharacterTable(Concatenation(r[1],".2"));
    m := r[2]; d := r[3]; h := r[4]; z := r{[5,6]};
    o := OrdersClassRepresentatives(a);
    check(IsOddInt(m) and z[1] <> z[2] and o{z} = [2*m,2*m], r);
    check(d in List(outer(a), x -> x[1]) and o[h] = m, r);
    check(PowerMap(a,2){z} = [h,h] and PowerMap(a,m){z} = [d,d], r);
    mark(r[1],d,"power");
  od;
  Print("Five pairs of power witnesses agree.\n");

  pairs := function(A, D, B, H)
    local c, value;
    c := SizesCentralizers(A);
    value := c[1] / (c[D]*c[B]) *
      Sum(Irr(A), v -> v[D]*v[B]*ComplexConjugate(v[H])/v[1]);
    check(IsPosInt(value), [Identifier(A),D,B,H,value]);
    return value;
  end;

  # T, D, h, B1, B2, and the two expected pair counts.
  products := [
    ["HS",23,2,22,23,[40,260]], ["Suz",38,3,38,39,[240,336]],
    ["Suz",39,3,38,39,[336,672]], ["Fi22",60,3,60,61,[80,576]],
    ["Fi22",61,3,60,61,[576,26352]], ["Fi22",62,2,60,61,[6336,399168]]
  ];
  for r in products do
    a := CharacterTable(Concatenation(r[1],".2"));
    d := r[2]; h := r[3]; b := r{[4,5]};
    check(b[1] <> b[2] and OrdersClassRepresentatives(a)[h] = 2, r);
    check(ForAll([d,b[1],b[2]], j -> j in List(outer(a), x -> x[1])),r);
    check(h in GetFusionMap(CharacterTable(r[1]),a),r);
    actual := List(b, j -> pairs(a,d,j,h));
    check(actual = r[6],[r,actual]);
    Print(r[1], " column ", d, " products ", actual, "\n");
    mark(r[1],d,"product");
  od;

  bounds := [["J3",18,120,90], ["McL",20,840,384]];
  for r in bounds do
    t := CharacterTable(r[1]);
    a := CharacterTable(Concatenation(r[1],".2"));
    d := r[2]; h := Position(ClassNames(t),"2a");
    check(h = 2 and GetFusionMap(t,a)[h] = 2,r);
    check(ForAll(Irr(t), v -> IsInt(v[h])),r);
    fixed := pairs(a,d,d,2);
    upper := Sum(Irr(t), v -> Maximum(0,v[h]));
    check(fixed = r[3] and upper = r[4] and fixed > upper,r);
    Print(r[1]," character comparison ",fixed," > ",upper,"\n");
    mark(r[1],d,"character");
  od;
  check(Set(tested) = Set(all),"test coverage");
  Print("Verified all 18 rows of Table 6 and all Appendix D tests.\n");
end)();
