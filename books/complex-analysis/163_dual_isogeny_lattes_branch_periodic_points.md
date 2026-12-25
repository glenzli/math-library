# 第一百六十三章 对偶同源、Lattès 有理映射的分歧和周期点

有限子群商将同源映射具体化为一个格包含及相应坐标公式。本章先说明怎样由任一同源构造反方向的对偶同源，使两次复合成为整数乘法。接着研究自同源在 Weierstrass 双覆盖下诱导的球面有理函数：在环面上无分歧的线性映射，经过双覆盖后具有十分明确的临界点、周期点和不变面积测度。

## 163.1 对偶同源的格构造

设 $E=\mathbb C/\Lambda$、$E'=\mathbb C/\Lambda'$，同源 $\varphi_c:E\to E'$ 对应 $c\ne0$、$c\Lambda\subset\Lambda'$，记次数 $N=[\Lambda':c\Lambda]$。有限商群 $\Lambda'/c\Lambda$ 的阶为 $N$，由 Lagrange 定理，每个元素被 $N$ 消灭。因此

$$
N\Lambda'\subset c\Lambda,\qquad
\frac Nc\Lambda'\subset\Lambda.
$$

于是定义反方向保原点同源

$$
\widehat\varphi_c:E'\to E,\qquad
[w]_{\Lambda'}\longmapsto[(N/c)w]_\Lambda .
$$

两次复合在复平面提升上都是乘 $N$，故

$$
\widehat\varphi_c\circ\varphi_c=[N]_E,\qquad
\varphi_c\circ\widehat\varphi_c=[N]_{E'} .
$$

由第160章知整数乘法度数为 $N^2$ 且次数相乘，因此 $\deg\widehat\varphi_c=N$。这一反向同源唯一：若另有群同态具有第一条复合等式，由 $\varphi_c$ 满射即知二者相等。本章在复环面群同态意义下称它为对偶同源。

还可精确描述其核。若 $v\in E[N]$，则 $\widehat\varphi_c(\varphi_c(v))=[N]v=0$。反过来若 $w\in\ker\widehat\varphi_c$，选 $v$ 使 $\varphi_c(v)=w$，则 $[N]v=0$。所以

$$
\ker\widehat\varphi_c=\varphi_c(E[N])\cong E[N]/\ker\varphi_c.
$$

最后一个同构合法，因为 $\ker\varphi_c\subset E[N]$（其群阶为 $N$）。由 $|E[N]|=N^2$、$|\ker\varphi_c|=N$，右侧具有 $N$ 个元素，符合对偶次数。若 $N=1$，对偶就是原同源的普通逆；若 $N>1$，它并不把每个目标点唯一提升回源点。

例如自然子群商 $E\to E_K$ 的提升为 $z\mapsto z$，对偶提升为 $z\mapsto Nz$，因为 $N\Lambda_K\subset\Lambda$。它允许把复杂整数乘法拆成两个低度数的同源。

## 163.2 从自同源得到球面有理映射

以下取 $\Lambda'=\Lambda$、$c\Lambda\subset\Lambda$，且 $N=|c|^2>1$，所以 $|c|>1$。写 $\pi:E\to\mathbb P^1$ 为 $\wp_\Lambda$ 双覆盖，即 $\pi([z])=\wp_\Lambda(z)$（原点取无穷远）。其纤维恰为 $\{z,-z\}$ 的符号轨道。事实上它是偶函数且度数二，除了分歧点，其余纤维的两个点恰为一对正负；在固定于取负的点处纤维单点但局部度数二。

记 $E[2]=\{z:2z=0\}$，其四个点在 $\pi$ 下的像组成分歧值集 $\mathcal B$，由三个半周期的 $x$ 值及无穷远构成。局部度数为

$$
e_\pi(z)=
\begin{cases}2,&z\in E[2],\\1,&z\notin E[2].\end{cases}
$$

在非零半周期处，因为 $y=\wp'$ 有简单零点，局部变化从二次项开始；在原点使用 $1/x$，其首项 $z^2$。这些事实在第58–59章的三次方程及局部行为中已经得到。

由于 $z\mapsto cz$ 与取负交换，$\wp(cz)$ 是偶的 $\Lambda$ 周期函数，存在有理函数 $R_c$ 满足

$$
R_c\circ\pi=\pi\circ\varphi_c .
$$

这称为由复环面自同源诱导的 Lattès 映射，本章只处理无平移的这一族。由复合次数相乘，$\deg R_c=N$。同时对任意整数 $k\ge1$，重复该关系给 $R_c^{\circ k}\circ\pi=\pi\circ\varphi_{c^k}$；故 $R_c^{\circ k}=R_{c^k}$，次数为 $N^k$。同理 $R_c\circ R_d=R_{cd}$ 若 $c,d$ 都是该格的自同源乘子，复合关系来自 $\pi$ 满射。

## 163.3 全部临界点及后临界集

对非恒定全纯映射的局部度数，复合满足乘法规律：若两个局部展开的首个非零变化项分别为 $u^m$ 与 $v^n$ 的非零倍，复合首项次数为 $mn$。由同源无分歧、半共轭关系，

$$
e_{R_c}(\pi(z))\,e_\pi(z)=e_\pi(cz).
$$

因为自同源把 $E[2]$ 映入 $E[2]$，$z\in E[2]$ 时两边的 $\pi$ 局部度数均二，所以 $e_{R_c}(\pi(z))=1$。若 $z\notin E[2]$ 且 $cz\notin E[2]$，仍为一。唯一真正的临界情形是

$$
z\notin E[2],\qquad cz\in E[2],
$$

此时局部度数二。因此所有临界点都是简单分歧点。因为 $E[2]$ 有四点，每点在 $\varphi_c$ 下恰有 $N$ 个原像，满足 $cz\in E[2]$ 的点共 $4N$ 个；其中恰有四个属于 $E[2]$（全都属于前者）。剩余 $4N-4$ 个点按取负配对，没有固定点，球面临界点数为

$$
\frac{4N-4}{2}=2N-2 .
$$

这与球面度数 $N$ 的 Riemann–Hurwitz 总分歧数相符，这里甚至明确知道每一点的位置和局部度数。临界值全在 $\mathcal B$，且 $R_c(\mathcal B)\subset\mathcal B$，所以所有临界值在正向迭代中始终落于最多四个点的集合。这是 Lattès 映射的后临界有限性；并非断言每个具体 $c$ 的后临界集都等于整个 $\mathcal B$。

## 163.4 周期点计数和局部乘子

固定 $k\ge1$。令 $w=\pi(z)$，则 $R_c^{\circ k}(w)=w$ 当且仅当 $\pi(c^k z)=\pi(z)$，等价于

$$
(c^k-1)z=0\quad\text{或}\quad(c^k+1)z=0\quad\text{在 }E.
$$

因为 $|c|>1$，$c^k\pm1$ 均为非零自同源乘子。两种解集 $A_+,A_-$ 的大小由第160章为 $|c^k-1|^2$ 与 $|c^k+1|^2$。其交集恰为 $I=\{z\in E[2]:c^kz=z\}$：若两等式同时成立，减去得 $2z=0$，且 $c^kz=z$；反过来条件显然满足两式。

符号取负在 $A_+\cup A_-$ 上作用，固定点正是 $I$。轨道数为非固定点数的一半加固定点数，故球面不同固定点总数

$$
\begin{aligned}
|\operatorname{Fix}(R_c^{\circ k})|
&=\frac{|A_+\cup A_-|+|I|}{2}\\
&=\frac{|c^k-1|^2+|c^k+1|^2}{2}=N^k+1 .
\end{aligned}
$$

这是不同的周期点（周期整除 $k$）的数量，不是全部最小周期恰为 $k$ 的数量。后者若记为 $p_k$，则 $N^k+1=\sum_{d\mid k}p_d$，从而由 Möbius 反演有 $p_k=\sum_{d\mid k}\mu(k/d)(N^d+1)$，其中 $\mu$ 是数论 Möbius 函数。也可从该有限递推逐个计算。

这些固定点都为排斥点。若 $z\notin E[2]$，在局部 $\pi'$ 非零，且 $c^kz=\pm z$ 模格，通过求导得到

$$
(R_c^{\circ k})'(\pi(z))
=c^k\frac{\pi'(c^kz)}{\pi'(z)}
=\pm c^k.
$$

符号来自 $\wp'$ 为奇函数。若 $z\in E[2]$，则固定条件意味着 $c^kz=z$ 模格。取基于 $z$ 的环面局部变量 $u$，球面局部坐标中的 $\pi(z+u)$ 的变化首项为 $Au^2$（包括无穷远处用倒数坐标），其中 $A\ne0$。在目标同一个局部坐标下，$\pi(c^kz+c^ku)$ 的变化首项为 $A(c^ku)^2$。故乘子为 $c^{2k}$。两类乘子模长分别为 $|c|^k>1$ 和 $|c|^{2k}>1$，均排斥，且不等于一。

进一步，周期点在球面稠密：仅考虑 $(c^k-1)z=0$ 的解，它们在复平面的提升是 $(c^k-1)^{-1}\Lambda$。这个格的基本胞直径等于源格基本胞直径除以 $|c^k-1|$，随 $k$ 增大趋零。因此任意 $z\in\mathbb C$ 可用这些提升点逼近，投影至环面再经连续的满射 $\pi$，得到球面上任意点均为周期点的极限。这里是显式的格密度证明，不需要一般有理动力系统的周期点分布定理。

## 163.5 由环面传下来的不变面积概率

令 $\mathcal A$ 为 $\mathbb C/\Lambda$ 的欧氏面积，$\lambda_E$ 为其归一化面积测度。对任意可积函数 $f$，自同源有 $N$ 张局部覆盖片，每张在局部的面积放大因子为 $|c|^2=N$。按局部逆分片变量换元（或者在目标有限个局部覆盖开集上分割积分），有

$$
\int_E f(\varphi_c z)d\lambda_E(z)=\int_E f(z)d\lambda_E(z).
$$

令 $\mu=\pi_*\lambda_E$，则 $R_c\circ\pi=\pi\circ\varphi_c$ 给 $\int F(R_c(w))d\mu(w)=\int F(w)d\mu(w)$，所以 $\mu$ 是球面的不变概率测度。

还可以写出明确的密度。对有限仿射坐标 $x$，避开三个半周期分歧值，每个点有两张反支，局部逆面积 Jacobian 为 $|\wp'(z)|^{-2}$；两张反支给相同的绝对值。而三次方程给 $|\wp'|^2=|4x^3-g_2x-g_3|$。因此对于欧氏平面面积 $dA_{\mathbb C}(x)$，

$$
\boxed{d\mu(x)=
\frac{2}{\mathcal A\,|4x^3-g_2x-g_3|}\,dA_{\mathbb C}(x).}
$$

在每个三次根附近，密度像常数乘 $|x-e|^{-1}$，为平面局部可积；在无穷远，密度 $O(|x|^{-3})$，也可积。分歧点本身原像为有限点，无原子。归一化由面积推前已经保证，不需要另行假设积分常数等于一。这个不变测度的密度并不是球面通常的旋转不变面积密度，它携带源椭圆曲线的三次多项式数据。

## 习题

<div data-mb-exercise="ch163-ex01">

从格指数构造对偶同源，证明两条乘法复合等式、唯一性及度数，并求对偶核与原曲线挠点群的关系。

</div>

<div data-mb-exercise="ch163-ex02">

对自同源乘子 $c$ 构造 $R_c$，证明其度数、迭代规律和局部度数恒等式。

</div>

<div data-mb-exercise="ch163-ex03">

完整计数 $R_c$ 的不同临界点及其局部度数，证明其后临界集包含在四个分歧值中。

</div>

<div data-mb-exercise="ch163-ex04">

计算周期整除 $k$ 的不同球面固定点数及最小周期计数式；证明所有周期点均排斥且其并集稠密。

</div>

<div data-mb-exercise="ch163-ex05">

证明环面归一化面积在自同源下不变，求其球面推前的密度，核对分歧值和无穷远附近的可积性。

</div>

[本章习题解答](SOLUTIONS.md#第一百六十三章)
