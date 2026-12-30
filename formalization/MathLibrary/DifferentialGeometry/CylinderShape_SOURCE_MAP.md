# Exercise 34.2 — true embedded cylinder shape and parallel area factor

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03; chapter 34 lines 54–58, paired answer 1893–1897, context 5–11 and 17–32. Actual global cylinder parameterization and local patch, real exterior normal Fréchet derivative, complete principal tangent frame, exact offset and actual patch area integrals.

完整原题和配答：真实三维EuclideanSpace中的圆柱侧面为x₁²+x₂²=R²，实际圆柱参数化全覆盖、局部标准经度带单射，原书不需端盖。真实单位法向是实际光滑水平投影除以半径，严格证明单位、朝外、与实际曲面微分两独立切方向垂直。真实Fréchet导数由线性法向映射本身计算，按S=−Dν读出在实际单位圆周向量和轴向向量的特征值−1/R和0，并证明参数化微分的整个像恰是这两个切向量张成的空间。真实法向偏移直接等于半径R+t的圆柱参数化，对R+t>0其外法向不变，真实形算子重新读出−1/(R+t)、0，并验证源(34.1)分式确切相等。按真实二维Gram行列式平方根计算原圆柱和偏移圆柱面积密度分别为R与R+t，面积比为1+t/R；对同轴高与角宽的单射经度坐标片，真实参数面积积分为R·(b−a)·(β−α)，严格比值得到同一因子。未假设一般平行超曲面公式或引入额外端面。

Exact source SHA256: 43e15914bc4a1b3c549a3e2594a5127b6722b22c9458a322ed9dc58c363bb8e7

Exact paired answer SHA256: 0abe1af59a02d9f83a65d8d09ccf2a4b1f4c7814028dc65aa4a108e1dc42e514
