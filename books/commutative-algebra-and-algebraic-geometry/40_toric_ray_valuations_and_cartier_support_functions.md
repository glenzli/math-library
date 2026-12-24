# 第四十章　沿射线量阶：怎样看出环面除子是 Cartier 的

上一章用锥的面描述了仿射环面概形中的轨道。在扇面上把这些仿射图粘起来以后，每条射线会留下一个边界除子。给些整数作边界的重数，并不一定能用局部方程实现它们；我们要证明，判断能否实现，可以落实成在每个锥上解一组整数线性方程。这些方程的符号也将决定下一章多面体的内外方向。

## 40.1　从公共面粘仿射图

设 $N$ 是格，$M=\operatorname{Hom}(N,\mathbb Z)$ 是对偶格，配对写为 $\langle m,v\rangle$。取有限有理强凸扇面 $\Sigma$，暂假设极大锥都满维，例如完备扇面符合此假设。对锥 $\sigma$，用第三十八章的正规环 $k[\sigma^\vee\cap M]$ 定义 $U_\sigma$；单项式记为 $\chi^m$。对于面 $\tau\subseteq\sigma$，可取整线性函数 $m_0$ 在 $\tau$ 上为零、在其余生成射线上为正。于是
$$
  k[\tau^\vee\cap M]=k[\sigma^\vee\cap M][(\chi^{m_0})^{-1}].
\tag{40.1}
$$
因为若 $m$ 对 $\tau$ 非负，则在 $m$ 上加足够大的整数倍 $m_0$，可使它对 $\sigma$ 的所有生成射线非负；反向包含沿 $\tau$ 直接成立。按公共面 $\sigma\cap\sigma'$ 给定的开图粘合，得到 $X_\Sigma$；所有图都含同一稠密环面 $T=\operatorname{Spec}k[M]$。

设 $\rho$ 是一条射线，$v_\rho$ 是它的原始格生成元。利用 $v_\rho$ 可扩充成 $N$ 的整数基，射线图 $U_\rho$ 的坐标环可写为 $k[z,z_2^{\pm1},\ldots,z_\ell^{\pm1}]$，其中 $\ell=\operatorname{rank}N$，且 $z$ 对应配对值一的基字符。射线的边界 $z=0$ 在此图中是素除子，其闭包记为 $D_\rho$。因此对任意 $m\in M$，
$$
                 \operatorname{ord}_{D_\rho}(\chi^m)=\langle m,v_\rho\rangle .
\tag{40.2}
$$
对非零 Laurent 多项式 $f=\sum_m c_m\chi^m$，沿该除子的阶是所有 $c_m\ne0$ 的配对值的最小值。同阶的不同单项式在 $z_2,\ldots,z_\ell$ 上指数不同，所以它们的首项之和不会消失。由面轨道对应，边界的余维一分量正是这些 $D_\rho$，且含于 $\sigma$ 的射线除子都经过 $U_\sigma$ 的环面固定点。

## 40.2　整线性支撑函数的必要性与充分性

给定不变 Weil 除子 $D=\sum_\rho a_\rho D_\rho$。我们用 $\mathcal O(D)$ 表示无极点条件 $\operatorname{div}(f)+D\ge0$ 定义的自反除子层。因为在 $T$ 上 $D$ 为零，其截面限制到 Laurent 多项式。由正规性，正则性可在余维一点检验；结合式 (40.2)，在 $U_\sigma$ 上有单项式基
$$
 \Gamma(U_\sigma,\mathcal O(D))
   =\bigoplus_{\substack{m\in M:\\
              \langle m,v_\rho\rangle\ge-a_\rho\ \text{对 }\rho\subseteq\sigma}}
        k\chi^m.
\tag{40.3}
$$

**定理 40.1。** $D$ 是 Cartier 除子，当且仅当对每个极大锥 $\sigma$，存在 $m_\sigma\in M$ 满足
$$
                   \langle m_\sigma,v_\rho\rangle=-a_\rho
                   \qquad(\rho\subseteq\sigma).
\tag{40.4}
$$
这时 $D$ 在图上的方程是 $\chi^{-m_\sigma}$，而 $\mathcal O(D)$ 在图上的生成元是 $\chi^{m_\sigma}$。

**证明。** 若有 $m_\sigma$，式 (40.3) 的指数集合就是 $m_\sigma+(\sigma^\vee\cap M)$，故得到局部生成元；两锥的数据在公共射线上取值相同，差在公共面上为零，相应字符是重叠图的单位。等价地，$D$ 的局部方程有正确的各边界阶，在环面内又无零极点，因而确实给出该除子。

反之，若 $D$ Cartier，则 $\mathcal O(D)$ 在 $U_\sigma$ 的环面固定点处秩一且自由。将式 (40.3) 的截面模掉该点的极大理想，得到一维纤维，至少有一个单项式映成非零。由 Nakayama 引理，这个单项式 $\chi^{m_\sigma}$ 在固定点附近生成 $\mathcal O(D)$。每个 $\rho\subseteq\sigma$ 的除子都含该固定点，因此其泛点也在这个邻域内。在泛点的一维离散赋值环上，$\mathcal O(D)$ 允许且只允许最低阶 $-a_\rho$；生成元必须恰达到该阶。由式 (40.2) 得到 (40.4)。$\square$

在 $\sigma$ 上令 $\varphi_D(v)=\langle m_\sigma,v\rangle$。公共面被其射线张成，故这些函数粘成扇面支撑上的整分段线性函数，射线值是 $-a_\rho$。反过来，每个这样的函数也由它的各射线值给出 Cartier 数据。给 $D$ 加上 $\operatorname{div}(\chi^u)$ 时，$m_\sigma$ 变为 $m_\sigma-u$，而不是加 $u$；这个约定保证它一直表示 $\mathcal O(D)$ 的局部截面。

## 40.3　一个真分数和两个局部方程

在二维锥 $\sigma=\langle(1,0),(1,2)\rangle$ 上，令第一条射线系数为零、第二条为一。式 (40.4) 给 $m=(0,-1/2)$，不是格点，所以这个不变 Weil 除子不是 Cartier；乘二以后由 $m=(0,-1)$ 实现。二维光滑锥的原始生成元构成基，不会遇到这种分母；但此处锥虽只有两条边，行列式为二，所以「锥是单纯形」不足以保证整解。

再看平面锥加中间射线 $(1,1)$ 的细分。设新射线的除子系数为一，两条旧射线系数为零。令 $x,y$ 为原平面坐标。在锥 $\langle(1,0),(1,1)\rangle$ 上解得 $m=(0,-1)$，局部方程为 $y$；在 $\langle(1,1),(0,1)\rangle$ 上解得 $m=(-1,0)$，方程为 $x$。在重叠图，$x/y$ 是单位。这是平面吹起的例外曲线，正好复核第三十五章的两张吹起图。可将上述支撑函数约定与 [Cox–Little–Schenck 的环面除子章节](https://www.math.ucdavis.edu/~babson/Toric-CLS.pdf#page=197) 对照。

## 习题

<div data-mb-exercise="ch40-ex01">

**练习 40.1。** 对原始射线 $v=(2,3)$，求 $f=\chi^{(3,-2)}+\chi^{(0,0)}+\chi^{(-1,1)}$ 的沿边界阶。解释前两个项的配对相同为何不会抵消。

</div>

<div data-mb-exercise="ch40-ex02">

**练习 40.2。** 二维锥的原始射线为 $(1,0),(1,3)$，除子系数为 $a,b$。解整 Cartier 条件，求该除子的最小正 Cartier 倍数。计算 $(a,b)=(1,3)$。

</div>

<div data-mb-exercise="ch40-ex03">

**练习 40.3。** 在平面吹起的例子里，新射线系数改为 $d$，两条旧射线仍为零。给出局部方程与重叠处的比值；若 $d=-2$，这个除子是否有效？

</div>

<div data-mb-exercise="ch40-ex04">

**练习 40.4。** 在 $\mathbb P^2$ 的扇面上，射线为 $(1,0),(0,1),(-1,-1)$。令它们的系数依次为 $0,0,d$，给出三个极大锥的 $m_\sigma$。

</div>

<div data-mb-exercise="ch40-ex05">

**练习 40.5。** 在正象限锥，令公共面为第一坐标射线。用式 (40.1) 写出对应开图的环，并单独检验一个在该开图正则、却不在整张仿射平面图正则的字符。

</div>

[本章习题解答](SOLUTIONS.md#第四十章)
