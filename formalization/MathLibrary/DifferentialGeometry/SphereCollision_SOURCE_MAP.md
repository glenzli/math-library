# Exercise 34.3 — actual first normal collision of two Euclidean unit spheres

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03; chapter 34 lines 60–64, paired answer 1899–1903, context 5–15 and 17–25. Real sphere subsets and normals, exact closest pair and threshold, same-sphere uniqueness, actual differential and focal point.

完整原题和配答：在真实三维 EuclideanSpace 中定义实际 Metric.sphere 球心 ±(1+δ)e₁、单位轴向量与相向最近点 ±δe₁，证明点属于真实球面。由三角不等式证明任意跨球面点的欧氏距离下界 2δ，最近点恰达到、球面不相交；已有真实外法向映射在这两个点实际为 ∓e₁，其实际法向偏移在δ时都到原点，行程确为δ。若任意两个不同球面法线相碰，其真实行程和至少2δ，因而两个行程均小于δ时不得相交。同一球面非负法向数据也由半径和径向比例严格唯一，因此首次外法向全局失单射的半径确为δ。已有真实欧氏单位球外法向 Fréchet 导数恒为I，按原书形算子号S=−Dν得−I、保切空间及实际切向微分为(1+t)I，真正法向坐标微分无核（正交切分量、法分量）对t≠−1成立，特别在δ>0时无退化且分母1−δ(−1)=1+δ非零。t=−1时实际偏移坍缩到球心且切向导数为零，证明向内焦距正好1。原设0<δ<1全部覆盖（主要结论事实上任何δ>0都成立）。不冒称一般任意超曲面管状邻域全局定理。

Exact source SHA256: 1f446436721c43afe30d81f19eb97a197e0ae7fc98d370595342c538e2158e2b

Exact paired answer SHA256: 79d56629efc3a5e4a59e9368b635d23c0f841fbe9a2aced616c813007e809c41
