# 第十九章　三次张量中既不全对称也不全交替的部分

把三次张量完全对称化或完全交替化，只能读出两条排列类型。还有一部分张量在交换前两个位置时会变号，却并不完全交替；它在整个三次张量中恰携带对称群的二维标准表示，也因此出现两个等价的不可约副本。本章用一个外积映射把每个副本认成真正的张量空间，再用一次三循环的迹求出它的特征标，不必逐幅列出所有权。

## 19.1　三种排列类型与一个混合重数空间

令 $d=\dim V\ge2$，$W=V^{\otimes3}$。$\mathfrak S_3$ 的平凡模与符号模各一维；对其在 $\mathbb C^3$ 的置换表示，取坐标和为零的平面，得到二维标准模 $S_{\mathrm{std}}$。这个平面不含非零常值向量，因而没有平凡子模；若含符号直线，它在换位 $(12)$ 的负特征方向应在 $(1,-1,0)$ 上，而 $(23)$ 不把这个方向送到其负方向，故也不存在这样的直线。因一维表示由换位的共同符号决定，且有限群表示可约时有不变补空间，标准模不可约。维数平方和 $1+1+4=6$ 等于群阶，所以三类已尽全体；这里也可用第十八章矩阵系数的独立性，额外不可约模的矩阵系数将使群上的函数空间超过六维。

由[双中心化定理](18_schur_weyl_double_centralizer_by_polarization.md)，作为两群的共同表示，
$$
W\simeq
\mathbf 1\otimes\operatorname{Sym}^3V
\ \oplus\ \operatorname{sgn}\otimes\bigwedge\nolimits^3 V
\ \oplus\ S_{\mathrm{std}}\otimes M .
\tag{19.1}
$$
前两项由对称化、交替化辨认：对六个置换取平均或取带符号平均，分别投影到相应不变型；在复数域上这些像与相应的张量商同构。若 $d=2$，外三次项为零。$M$ 可定义为 $\operatorname{Hom}_{\mathfrak S_3}(S_{\mathrm{std}},W)$，即混合类型的重数空间，不等于二维标准模本身。

## 19.2　用第一处反对称而未全交替来实现混合模

**定理 19.1（一次楔积的核）。** $\operatorname{GL}(V)$ 的混合模 $M$ 与
$$
\ker\left(\Lambda^2 V\otimes V
 \xrightarrow{\, (u\wedge v)\otimes w\mapsto u\wedge v\wedge w\,}
 \Lambda^3 V\right)
\tag{19.2}
$$
同构。它不可约，维数为 $d(d^2-1)/3$，其最高方向（按上三角 Borel）可取 $(e_1\wedge e_2)\otimes e_1$。

**证明。** $P_{(12)}$ 的负特征空间由前两个位置作反对称得到，按 $(u\wedge v)\otimes w\mapsto (u\otimes v-v\otimes u)\otimes w$ 与 $\Lambda^2 V\otimes V$ 自然同构。在 (19.1) 的三个 $S_3$ 方向上，这个换位的负特征空间维数依次是零、一、一；标准模最后一个数字也可直接从 $(1,-1,0)$ 看到。因此该空间作为 $\operatorname{GL}(V)$-模是 $\Lambda^3V\oplus M$。

用前两处反对称的识别再取全交替商，正好得到 (19.2) 的楔积（差至多一个非零的归一常数）。它在符号分量上同构，在标准分量上为零，因为全交替投影在任意标准模里没有像。也可以直接验证楔积有等变的截面
$$
u\wedge v\wedge w\longmapsto\tfrac13\bigl((u\wedge v)\otimes w+
 (v\wedge w)\otimes u+(w\wedge u)\otimes v\bigr).
$$
故核就是混合一份。其维数为 $d\binom d2-\binom d3=d(d^2-1)/3$，对 $d\ge2$ 非零；因此由定理 18.2，它不可约。所给方向因重复 $e_1$ 入核，且每个上三角升根方向 $E_{ij}$、$i<j$ 或者杀掉所有因子，或者只把 $e_2$ 变成 $e_1$ 而使楔积消失。对角作用给权 $(2,1,0,\ldots,0)$，转成 $\mathfrak{sl}_d$ 的相邻差：$d\ge3$ 时是 $(1,1,0,\ldots,0)$，$d=2$ 时是 $(1)$。$\square$

在 $d=3$ 且限制到 $\operatorname{SL}_3$ 的情形，选定一个体积形式可把 $u\wedge v$ 认作对偶向量 $w\mapsto\mathrm{vol}(u,v,w)$。于是 $\Lambda^2V\otimes V\simeq V^\vee\otimes V$，楔积正对应迹，$M$ 就成为八维迹零矩阵的伴随模。这里的体积形式在 $\operatorname{SL}_3$ 不变；若保持整个 $\operatorname{GL}_3$，还要带上 $\det V$ 的因子，不能把两种作用混同。

## 19.3　只用两条迹式抽出混合特征标

记 $\chi_s,\chi_a,\chi_m$ 分别为 $\operatorname{Sym}^3V,\Lambda^3V,M$ 的特征标。对任意 $g\in\operatorname{GL}(V)$，先令置换为恒等，再令它为一个三循环，比较 (19.1) 的两条迹：
$$
\begin{aligned}
(\operatorname{tr}g)^3&=\chi_s(g)+\chi_a(g)+2\chi_m(g),\\
\operatorname{tr}(g^3)&=\chi_s(g)+\chi_a(g)-\chi_m(g).
\end{aligned}
\tag{19.3}
$$
第一条就是张量幂乘迹。第二条的左边由张量基中的迹沿三循环收缩指标得到（见练习 18.5）；右边三循环在平凡与符号模都取 $1$，在标准模的迹为 $-1$，因为全置换三维模的迹为零再减去平凡线。两式相减便得
$$
\chi_m(g)=\frac{(\operatorname{tr}g)^3-\operatorname{tr}(g^3)}3 .
\tag{19.4}
$$
单位元处重得维数；任意包含 Jordan 块的 $g$ 也满足该式，因为证明只用迹与两群作用，并未假定可对角化。这里分别抽取一个混合模的迹与整个混合等型部分的迹；后者是 $2\chi_m$。这是[第十八章](18_schur_weyl_double_centralizer_by_polarization.md)把重数方向与排列方向分开的一个可直接核验的后果。

## 习题

[查看本章题解](SOLUTIONS.md#第十九章)

<div data-mb-exercise="ch19-ex01">

**练习 19.1。** 取 $\dim V=2$。用 (19.2) 识别 $M$，并写出三次张量幂限制到 $\operatorname{SL}_2$ 后的分解。为什么出现两个二维副本，不是一个新的四维不可约模？

</div>

<div data-mb-exercise="ch19-ex02">

**练习 19.2。** 在 $\dim V=3$ 时写出通过体积形式识别 $\Lambda^2V\otimes V$ 与矩阵空间的映射，证明其将楔积变成迹。若不将作用限制到 $\operatorname{SL}_3$，补上正确的行列式因子。

</div>

<div data-mb-exercise="ch19-ex03">

**练习 19.3。** 对 $g=\operatorname{diag}(1,2,3)$，用 (19.4) 求 $\chi_m(g)$，并用张量幂与外三次的迹算 $\chi_s(g)$。再从三次单项式的本征值直接验算后一数值。

</div>

<div data-mb-exercise="ch19-ex04">

**练习 19.4。** 将完全对称和完全交替两个投影加起再从恒等减去，求混合等型空间的投影，用两个三循环来写；计算它在 $e_1\otimes e_1\otimes e_2$ 上的值。

</div>

<div data-mb-exercise="ch19-ex05">

**练习 19.5。** 对 $d\ge3$，用 (19.2) 证明 $(e_1\wedge e_2)\otimes e_3$ 的混合分量等于它减去哪个纯交替项。证明所得非零，并核对它确实被楔积映射杀掉。

</div>
