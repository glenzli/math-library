# 第七十五章　爆破增加哪些 Hodge 数，又保留哪些全纯形式

点爆破产生的新类是例外除子类的幂，所以它们的复类型并不神秘：只增加在对角线上。全纯微分则讲另一个故事。把它们限制到例外除子以外，再送回原流形，只缺一个点；多复变的 Hartogs 延拓恰能补掉这个点。于是典范丛可以发生改变，典范丛的正次幂的全局截面数却一个不变。

## 75.1　新增的类恰为 $(j,j)$ 型

设 $X$ 紧致连通且 Kähler，复维数 $n\ge2$，$\pi:\widetilde X\to X$ 为一点爆破，$E$ 为例外除子。由[第七十二章](72_kahler_metrics_on_point_blowups.md)，$\widetilde X$ 仍是紧致 Kähler 流形。用[第六十六章](66_hodge_decomposition_and_harmonic_representatives.md)的 Hodge 分解，将 $H_{\bar\partial}^{p,q}$ 通过调和代表认作复 de Rham 群中的 $(p,q)$ 直和分量。全纯映射拉回保持该分量：如果以 $d$-闭纯型形式表示类，拉回仍然如此；新度量的调和投影也保持类型，因为 Laplace 算子及其核按类型分解，且不同型的空间正交。因而拉回的类在目标中仍为同一型。

[第七十四章](74_de_rham_cohomology_ring_of_a_point_blowup.md)已证明复化后唯一新增的生成元是 $e^j$，其中 $e=c_1(\mathcal O(E))$ 且 $1\le j\le n-1$。$e$ 有实闭 $(1,1)$ 代表，故其 $j$ 次幂为 $(j,j)$ 型。原空间和爆破空间又都有 Hodge 直和分解，所以逐个型比较 (74.4) 得
$$
      h^{p,q}(\widetilde X)=
         \begin{cases}
             h^{p,q}(X)+1,& p=q,\ 1\le p\le n-1,\\
             h^{p,q}(X),&\text{其余情形}.
         \end{cases}
\tag{75.1}
$$
这里 $h^{p,q}$ 是 Dolbeault 群的复维数；式 (75.1) 使用 Kähler 结构来将拓扑计算按类型读出，而不只是一句实偶数次 Betti 数增加。

## 75.2　Hartogs 把缺的点补回来，但不会抹去 Jacobian

对任意复流形 $X$ 的一点爆破（本节不要求 Kähler），$\pi$ 在 $E$ 的补集给双全纯同构到 $X\setminus\{p\}$。给定 $\widetilde X$ 上的全纯 $q$ 形式，$0\le q\le n$，可先在补集送回原流形，再在 $p$ 的坐标中逐个系数应用[第十一章](11_compact_dbar_solutions_and_hartogs_extension.md)的 Hartogs 延拓。新系数延伸到整球，给 $X$ 上的全局全纯形式；再拉回后与原形式在补集相同，故处处相同。唯一性也只需补集稠密。这给全局全纯 $q$ 形式的拉回同构。证明要求 $n\ge2$，因为补点延拓用到 Hartogs，不能不加解释地在复维一照搬。

对 $K_X^{\otimes r}$ 的截面（$r\ge1$），同理在原坐标用局部标架 $(dz_1\wedge\cdots\wedge dz_n)^{\otimes r}$，系数可以过缺点延伸。由[第七十一章](71_strict_transforms_and_canonical_discrepancy.md)的 Jacobian 公式，延伸后沿 $\pi$ 拉回为一份全纯多重顶微分，而且在每个例外图中分子都含 $t^{r(n-1)}$。因此
$$
        H^0(X,K_X^{\otimes r})\xrightarrow[\simeq]{\ \pi^*\ }
                      H^0(\widetilde X,K_{\widetilde X}^{\otimes r}),
                       \qquad r\ge1 .
\tag{75.2}
$$
特别地，若两空间紧致，各个多重典范截面维数（也称多重亏格）都不变。若原截面在 $p$ 的局部系数还消失 $m$ 阶，(71.3) 进一步显示例外上的一般消失阶为 $r(n-1)+m$，因为最低齐次项不会在整个例外空间恒零。若原顶形式处处非零，拉回的顶形式仍然存在，却一定沿 $E$ 消失；这是截面维数不变不等于典范丛不变的一个具体例子。

## 75.3　负次幂面临的是相反的约束

给整数 $r\ge1$，对 $K_X^{-r}$（典范丛对偶的 $r$ 次张量幂），仍可把 $\widetilde X$ 上的截面送回 $X\setminus\{p\}$，再用 Hartogs 得到 $X$ 上的截面。反方向不再是任一截面都允许：在 $p$ 处其仿射局部系数若为 $f$，在爆破图中按微分对偶的逆变换，系数是
$$
               \text{非零常因子}\,\cdot\,\frac{f(\pi(t,w))}{t^{r(n-1)}} .
\tag{75.3}
$$
若 $f$ 至少消失 $r(n-1)$ 阶，(71.3) 保证这是全纯的。若非零的 $f$ 消失阶较小，它的首个非零齐次项在某些方向非零，于这些方向上的一般点 (75.3) 确有极点，不会全纯延伸。零截面自然满足任何阶数要求。因此 $H^0(\widetilde X,K_{\widetilde X}^{-r})$ 对应于原截面中在 $p$ 至少消失 $r(n-1)$ 阶者。例如爆破 $\mathbb P^2$ 的一个点后，反典范截面不再是任意三次齐次式，而是经过爆破点的三次齐次式。

## 习题

<div data-mb-exercise="ch75-ex01">

**练习 75.1。** 求 $\mathbb P^2$ 在 $r\ge1$ 个互异点爆破后的 Hodge 数。可先用 Betti 数与 $H=[\omega_{\mathrm{FS}}]$ 的纯型来确定 $\mathbb P^2$ 的 Hodge 数，再逐次爆破。

</div>

<div data-mb-exercise="ch75-ex02">

**练习 75.2。** 在复维数二的紧致平坦复环面上爆破一点，计算新的 $h^{1,1},h^{2,0},h^{1,0}$ 与 $b_2$。其中哪些类来自例外曲线？

</div>

<div data-mb-exercise="ch75-ex03">

**练习 75.3。** 光滑四次曲面 $S\subset\mathbb P^3$ 在一点爆破得 $\widetilde S$。对每个 $r\ge1$ 求 $H^0(\widetilde S,K_{\widetilde S}^{\otimes r})$ 的维数，并求任一非零截面沿例外曲线的消失阶。是否可能有全局处处不消失的正次多重顶微分？

</div>

<div data-mb-exercise="ch75-ex04">

**练习 75.4。** 定义 $a(X)=\sum_{q=0}^n(-1)^q h^{0,q}(X)$。对紧致 Kähler 流形的点爆破，说明 $a(X)$ 是否改变，并与上一章的 $\chi_{\mathrm{dR}}$ 改变量比较。

</div>

<div data-mb-exercise="ch75-ex05">

**练习 75.5。** 在 $p=[1:0:0]$ 爆破 $\mathbb P^2$，对任一整数 $r\ge1$，求 $H^0(\widetilde X,K_{\widetilde X}^{-r})$ 的维数。用齐次单项式验证删掉的条件全部线性独立，再列出 $r=1,2$ 的结果。

</div>

[本章习题解答](SOLUTIONS.md#第七十五章)
