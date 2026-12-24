# 第六十六章　Lauricella FD 的微分方程与系数递推

第六十四章给出了 Lauricella 多变量超几何函数的级数，第六十五章给出了所对应的 Dirichlet 负幂积分的参数变换。本章将级数相邻系数的比值转化为微分方程。这些方程不仅能检验卷积、微分和数值计算的结果，还能在原点附近唯一决定归一化解析解；其中不同方向间的二阶方程揭示了多个坐标变量并非彼此独立。

## 66.1 多次幂算子和系数递推

设 $m=r-1\ge1$，形状参数 $\beta_1,\ldots,\beta_{m+1}>0$，$B=\sum_{i=1}^{m+1}\beta_i$，指数 $q\in\mathbb R$。采用第六十四章的记号，令

$$
F(\boldsymbol z)=F_D^{(m)}(q;\beta_1,\ldots,\beta_m;B;\boldsymbol z)
=\sum_{\boldsymbol k\ge0}A_{\boldsymbol k}\boldsymbol z^{\boldsymbol k},
\qquad
A_{\boldsymbol k}=\frac{(q)_{|\boldsymbol k|}}{(B)_{|\boldsymbol k|}}
\prod_i\frac{(\beta_i)_{k_i}}{k_i!}.
$$

该级数在复多圆盘 $\max_i|z_i|<1$ 绝对且在每个较小闭多圆盘一致收敛（第六十四章的总次数尾估计对复模长同样成立）。因此它给出多变量解析函数，可在内部逐项微分。若 $\boldsymbol e_i$ 为第 $i$ 个单位多指标，Pochhammer 递推给出

$$
(k_i+1)(B+|\boldsymbol k|)A_{\boldsymbol k+\boldsymbol e_i}
=(q+|\boldsymbol k|)(\beta_i+k_i)A_{\boldsymbol k}.
$$

这个乘法等式没有除以 $A_{\boldsymbol k}$，所以即使 $q$ 为非正整数、级数发生终止也成立。定义 Euler 算子

$$
\theta_i=z_i\partial_{z_i},\qquad \theta=\sum_{j=1}^m\theta_j.
$$

它们作用于 $\boldsymbol z^{\boldsymbol k}$ 时的乘子分别为 $k_i,|\boldsymbol k|$，且相互交换。将递推两侧作为相邻系数比较，得到方程组

$$
\boxed{
\theta_i(\theta+B-1)F
=z_i(\theta+q)(\theta_i+\beta_i)F,\qquad 1\le i\le m.}
$$

验证方式：在 $\boldsymbol z^{\boldsymbol k}$ 项上，左侧为 $k_i(|\boldsymbol k|+B-1)A_{\boldsymbol k}$；若 $k_i\ge1$，右侧为 $(q+|\boldsymbol k|-1)(\beta_i+k_i-1)A_{\boldsymbol k-\boldsymbol e_i}$。若 $k_i=0$，两侧都为零。

## 66.2 通常导数形式与解析唯一性

在 $\theta_i\theta F$ 中，$\theta_i^2F=z_i^2F_{ii}+z_iF_i$，其中下标为偏导数；其余方向贡献 $z_iz_jF_{ij}$。展开 66.1 中的方程，再消去公共因子 $z_i$（在 $z_i\ne0$ 的开集上成立，再由解析连续性至 $z_i=0$），得

$$
\begin{aligned}
&z_i(1-z_i)F_{ii}
+(1-z_i)\sum_{j\ne i}z_jF_{ij}
+[B-(q+\beta_i+1)z_i]F_i\\
&\hspace{2em}-\beta_i\sum_{j\ne i}z_jF_j
-q\beta_i F=0.
\end{aligned}
$$

当 $m=1$，这恰为 Gauss 超几何方程。多变量版本包含混合二阶项，不能仅把其他坐标当成常数后忽略这些项。

**定理 66.1（归一化解析解唯一）。** 原点某邻域内，若解析函数 $G$ 满足 66.1 的全部方程且 $G(0)=1$，则其 Taylor 级数与 $F$ 相同，故在邻域内 $G=F$。

**证明。** 把 $G=\sum_{\boldsymbol k}g_{\boldsymbol k}\boldsymbol z^{\boldsymbol k}$ 代入方程，比系数得与 66.1 相同的递推。逐总次数归纳，$g_{\boldsymbol 0}=1$；每个非零 $\boldsymbol k$ 可选某个 $k_i>0$ 由 $\boldsymbol k-\boldsymbol e_i$ 递推，因为 $k_i(|\boldsymbol k|+B-1)>0$，系数唯一确定。已构造的 $A_{\boldsymbol k}$ 满足全部递推，故不同递推方向不会引起矛盾。此证明只给出解析解唯一，不排除某个奇性点附近存在其他非解析解。

## 66.3 坐标之间的二阶关系

当 $i\ne j$，还有一条较简洁的方程

$$
(z_i-z_j)F_{ij}=\beta_jF_i-\beta_iF_j.
$$

可直接比系数证明。令 $n=|\boldsymbol k|$、$C_{\boldsymbol k}=(q+n)A_{\boldsymbol k}/(B+n)$。则递推给出

$$
(k_i+1)A_{\boldsymbol k+\boldsymbol e_i}=(\beta_i+k_i)C_{\boldsymbol k}.
$$

左侧方程的 $\boldsymbol z^{\boldsymbol k}$ 项为

$$
\begin{aligned}
&k_i(k_j+1)A_{\boldsymbol k+\boldsymbol e_j}
-k_j(k_i+1)A_{\boldsymbol k+\boldsymbol e_i}\\
&=(k_i\beta_j-k_j\beta_i)C_{\boldsymbol k}.
\end{aligned}
$$

这里若 $k_i$ 或 $k_j$ 为零，相应项自然为零。右侧系数同样为

$$
\left[\beta_j(\beta_i+k_i)-\beta_i(\beta_j+k_j)\right]C_{\boldsymbol k}
=(k_i\beta_j-k_j\beta_i)C_{\boldsymbol k}.
$$

所以恒等式成立。不需要假定 $z_i\ne z_j$；特别在 $z_i=z_j$ 上有 $\beta_jF_i=\beta_iF_j$，与第六十四章同值变量形状参数合并的结论一致。只有在主动改写为 $F_{ij}=(\beta_jF_i-\beta_iF_j)/(z_i-z_j)$ 时才要避开该超平面。

## 66.4 导数和指数互补变换

由多指标逐项微分，若 $\boldsymbol \ell\ge0$，$s=|\boldsymbol\ell|$，则

$$
\partial^{\boldsymbol\ell}_{\boldsymbol z}F
=\frac{(q)_s}{(B)_s}\prod_i(\beta_i)_{\ell_i}
F_D^{(m)}(q+s;\boldsymbol\beta'+\boldsymbol\ell;B+s;\boldsymbol z),
$$

其中 $\boldsymbol\beta'=(\beta_1,\ldots,\beta_m)$。这也可从 Dirichlet 积分微分和形状参数平移直接推出（第六十五章）；新总形状参数与分母指数同步增加，未改变基准坐标 $\beta_{m+1}$。

对于真实组 $z_i<1$，允许用正参数 Dirichlet 积分将 $F$ 定义到单位圆盘之外。第六十五章的全实指数倒数关系应用于 $x=(1-z_1,\ldots,1-z_m,1)$，得到

$$
F_D^{(m)}(q;\boldsymbol\beta';B;\boldsymbol z)
=\prod_{i=1}^m(1-z_i)^{-\beta_i}
F_D^{(m)}\left(B-q;\boldsymbol\beta';B;
\left(\frac{z_i}{z_i-1}\right)_{i=1}^m\right).
$$

每个变换后参数仍小于一，因为 $1-z_i/(z_i-1)=1/(1-z_i)>0$。若所有 $z_i<0$，变换后变量均落入 $[0,1)$，可利用原级数及其尾界计算。若某个 $z_i$ 很接近一，变换反而可能使模长变大；不能无条件声称该变换都会改善级数收敛。

## 66.5 习题

<div data-mb-exercise="ch66-ex01">

用相邻 Pochhammer 系数证明 Euler 算子方程，并说明 $q$ 为非正整数时为什么等式仍有效。

</div>

<div data-mb-exercise="ch66-ex02">

展开 Euler 方程为通常二阶偏导的形式，并证明归一化解析解在原点附近唯一；特别核对单变量 Gauss 方程。

</div>

<div data-mb-exercise="ch66-ex03">

逐系数证明坐标间的二阶关系 $(z_i-z_j)F_{ij}=\beta_jF_i-\beta_iF_j$，说明在 $z_i=z_j$ 时可推出什么。

</div>

<div data-mb-exercise="ch66-ex04">

逐项微分导出任意多指标导数公式。取 $m=2,\beta_1=\beta_2=\beta_3=1,q=2$，求 $F_1(0),F_{11}(0),F_{12}(0)$（这里下标表示偏导数）。

</div>

<div data-mb-exercise="ch66-ex05">

用第六十五章的倒数关系证明 66.4 的变量变换，并说明对 $(z_1,z_2)=(-3,-7)$ 变换前后级数的可用性；验证在 $q=B$ 时公式恢复因子乘积。

</div>

[本章习题解答](SOLUTIONS.md#第六十六章)
