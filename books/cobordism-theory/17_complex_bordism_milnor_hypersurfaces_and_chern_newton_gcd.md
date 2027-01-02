# 第十七章　复配边中的 Milnor 超曲面与 Chern–Newton 数

在复维数三，复射影空间的顶 Newton 数是四。把两个射影平面的乘积切一刀，却会得到一个 Newton 数为负六的复三维流形。把这些流形作为配边类相加，可以得到读数二，而只用复射影三维空间做不到。本章解释这两个整数从哪里来，并用同一计算找出每个复维数中这些几何例子所能实现的最小正读数。

## 17.1 稳定复切丛与 Chern–Newton 数

闭实 $2n$ 维光滑流形 $M$ 的**稳定复结构**，是在 $TM\oplus\mathbb R^{2r}$ 上给定复向量丛结构，按添标准平凡复丛和同伦取等价。平凡实因子沿用固定方向，故复丛方向给 $M$ 一个方向。复流形的切丛自带此结构。稳定复配边允许在 $W^{2n+1}$ 的切丛上先补充奇数维平凡实丛；限制到边界后用 $TW|_{\partial W}\cong T\partial W\oplus\mathbb R$，与外向法线相配，得到边界稳定复结构。配边类记在 $\Omega_*^{\mathrm U}$ 中，次数用实维数。

对复丛 $E$，令 $s_j^{\mathbb C}(E)$ 为形式 Chern 根的 $j$ 次幂和，换成 Chern 类的整系数多项式，位于 $H^{2j}(-;\mathbb Z)$。添平凡复线不改变它；直和的根并在一起，故 $s_j^{\mathbb C}(E\oplus F)=s_j^{\mathbb C}(E)+s_j^{\mathbb C}(F)$。记
$$
S_n[M]=\langle s_n^{\mathbb C}(TM_{\rm st}),[M]\rangle ,
$$
其中 $TM_{\rm st}$ 表示所选稳定复切丛，而非任意给 $TM$ 一个复结构。

**命题 17.1（读数对配边不变，且看不见正维乘积）。** $S_n$ 在 $\Omega_{2n}^{\mathrm U}$ 上是取值于 $\mathbb Z$ 的群同态。若 $M=X\times Y$，两因子都有正维并使用乘积稳定复结构，则 $S_n[M]=0$。

**证明。** 相应稳定 Chern 类自然地从配边流形限制到边界。整系数相对基本类的边界是按诱导方向的 $\partial W$ 基本类；它在 $W$ 的绝对同调中为零。因此从 $W$ 限制至 $\partial W$ 的任何同次数上同调类，在边界基本类上的求值都为零。对不交并求和给出群同态。对乘积，直和可加性把 $s_n^{\mathbb C}$ 写成两个因子上同次数类的拉回之和；两因子实维数都小于 $2n$，所以二者皆零。

负配边类可具体实现：在 $TM_{\rm st}$ 旁添一份平凡复线，把这一份的复结构取共轭，保留其指定实坐标。Chern 类不变，但相对于该实坐标的复方向反转，于是基本类变为 $-[M]$。在柱体 $M\times[0,1]$ 上把时间切线与一维外加实线组成一个复平面，两端的外法线相反，正好给出这两个边界结构。因此下文的整数线性组合可以用实际稳定复流形的不交并实现，无需要求负项本身为复代数簇。

## 17.2 Milnor 超曲面的特征数

在 $\mathbb{CP}^d$ 上令 $x=c_1(\mathcal O(1))$，按复方向取 $\langle x^d,[\mathbb{CP}^d]\rangle=1$。标配的射影切丛序列来自 $T_{[\ell]}\mathbb{CP}^d=\operatorname{Hom}(\ell,\mathbb C^{d+1}/\ell)$：张量 $\ell^*$ 得到
$$
0\longrightarrow\mathcal O\longrightarrow \mathcal O(1)^{\oplus(d+1)}
\longrightarrow T\mathbb{CP}^d\longrightarrow0 .
$$
它作为拓扑复丛序列可选度量分裂。因此 $s_j^{\mathbb C}(T\mathbb{CP}^d)=(d+1)x^j$ 且 $S_d[\mathbb{CP}^d]=d+1$。

给 $1\le i\le j$，令 $H_{i,j}$ 是 $\mathbb{CP}^i\times\mathbb{CP}^j$ 中
$$
\sum_{\ell=0}^{i}z_\ell w_\ell=0
$$
定义的 Milnor 超曲面。把两个因子上 $\mathcal O(1)$ 的第一 Chern 类分别记为 $x,y$。方程是 $\mathcal O(1,1)$ 的截面：固定 $[z]$，它在 $w$ 上为非零线性泛函的齐次方程。该泛函在其零点直线 $\ell_w$ 上为零，在商空间 $\mathbb C^{j+1}/\ell_w$ 上仍非零，所以在 $w$ 的切方向上导数满秩。于是整截面横截零截面，超曲面光滑，复维数 $n=i+j-1$。法线丛是 $\mathcal O(1,1)|_H$，其基本类推入环境空间后与 $x+y$ Poincaré 对偶。这一步使用横截截面的零集代表该线丛 Euler 类，而复线的 Euler 类即第一 Chern 类。

**定理 17.2（Milnor 超曲面的顶 Newton 数）。** 若 $2\le i\le j$，有
$$
S_{i+j-1}[H_{i,j}]=-\binom{i+j}{i}.
\tag{17.1}
$$

**证明。** 法向短正合列说明 $TH$ 与法线丛的直和同构于环境切丛在 $H$ 上的限制。用直和可加性将 $s_n^{\mathbb C}(TH)$ 写为
$$
\left[(i+1)x^n+(j+1)y^n-(x+y)^n\right]\big|_{H}.
$$
将此环境表达式乘上 $x+y$ 后求环境顶次数系数 $[x^iy^j]$，就等于在 $H$ 上求值。在环 $\mathbb Z[x,y]/(x^{i+1},y^{j+1})$ 中，$n>i,j$，故前两项都消失；余下 $-(x+y)^{i+j}$ 的系数正是式（17.1）。若一侧为 $\mathbb{CP}^1$，不能执行这一步消去，见练习 17.2。

## 17.3 特征数的整数像与不可分解生成元

**定理 17.3（这些例子生成的整数读数像）。** 固定 $n\ge1$，令 $\mathcal B_n$ 是 $\Omega_{2n}^{\mathrm U}$ 中由 $[\mathbb{CP}^n]$ 及全部 $[H_{i,j}]$（$2\le i\le j,\ i+j=n+1$）生成的加法子群。则
$$
S_n(\mathcal B_n)=m_n\mathbb Z,\qquad
m_n=
\begin{cases}
p,&n+1=p^a\text{，其中 }p\text{ 为素数且 }a\ge1,\\
1,&n+1\text{ 不是素数幂}.
\end{cases}
\tag{17.2}
$$

**证明。** 设 $N=n+1$。射影空间给出 $N=\binom N1$，超曲面给出 $\binom Nk$ 的相反数，其中 $2\le k\le\lfloor N/2\rfloor$。利用 $\binom Nk=\binom N{N-k}$，该族读数的最大公因数就是所有内部二项式系数的最大公因数。

若素数 $p$ 整除这个公因数，必有 $p\mid N$。写 $N=p^a u$ 且 $p\nmid u$。在 $\mathbb F_p[t]$ 中
$$
(1+t)^N=(1+t^{p^a})^u .
$$
如果 $u>1$，内部项 $t^{p^a}$ 的系数是 $u\not\equiv0\bmod p$，矛盾。所以只有 $N=p^a$ 时才有这样的素因子，且这时 $1+t^N$ 的展开说明该素因子确实整除全部内部系数。为排除更高幂，取 $k=p^{a-1}$。恒等式
$$
\binom Nk=\frac{N}{k}\binom{N-1}{k-1}=p\binom{N-1}{k-1}
$$
中，最后的二项式系数不被 $p$ 整除：模 $p$，$(1+t)^{N-1}=(1+t^N)/(1+t)$ 的次数小于 $N$ 的系数为 $(-1)^d$，取 $d=k-1$ 即可。故最大公因数恰为 $m_n$。最后由 Bézout 恒等式取整数线性组合，读数恰为 $m_n$；这也涵盖只有 $\mathbb{CP}^n$ 的 $n=1,2$ 情形。

式（17.2）只从上述几何例子的特征数推出。若进一步要断言 $m_n$ 是**所有**稳定复流形的最小正读数，并判别某个类是否生成整数不可分解商，则需使用复配边环的拓扑计算。作为外部输入，Milnor–Novikov 定理给出 $\Omega_*^{\mathrm U}$ 是每个正偶实维数一个变量的整系数多项式环，且次数 $2n$ 的不可分解商经 $S_n$ 同构到 $m_n\mathbb Z$；于是上述 Bézout 组合各给一个多项式生成元。一般读数看不见可分解项，并不意味着只有一个完整的特征数需要考虑。环计算见 [Novikov 1962](https://www.mathnet.ru/eng/sm4658)，几何构造与选择整生成元的动机见 [Thom 对 Milnor 工作的报告](https://www.numdam.org/item/SB_1958-1960__5__169_0/)。

## 习题

<div data-mb-exercise="ch17-ex01">

**练习 17.1。** 以 $c_1,c_2$ 表示 $s_2^{\mathbb C}$，并独立展开 $c(T\mathbb{CP}^2)$ 计算 $S_2[\mathbb{CP}^2]$。

</div>

<div data-mb-exercise="ch17-ex02">

**练习 17.2。** 用环境顶系数公式分别求 $S_1[H_{1,1}]$ 与 $S_j[H_{1,j}]$（$j\ge2$）。说明为什么不能直接用式（17.1）。

</div>

<div data-mb-exercise="ch17-ex03">

**练习 17.3。** 在复维数三，用 $\mathbb{CP}^3$ 和 $H_{2,2}$ 实现读数二。再计算 $H_{2,2}$ 的 $c_1^3$ 数，说明该数与 Newton 数不同。

</div>

<div data-mb-exercise="ch17-ex04">

**练习 17.4。** 在复维数五，以 $\mathbb{CP}^5,H_{2,4},H_{3,3}$ 实现读数一，写出组合并解释负号对应的稳定复流形。

</div>

<div data-mb-exercise="ch17-ex05">

**练习 17.5。** 在复维数七，计算所有允许超曲面以及 $\mathbb{CP}^7$ 的顶 Newton 数，并实现最小正读数。为何 $\mathbb{CP}^7$ 自己不是该次数的整数多项式生成元，却可以作为有理生成元？

</div>

[本章习题解答](SOLUTIONS.md#第十七章)
