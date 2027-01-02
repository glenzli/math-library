# 第一百六十三章 对偶同源与 Lattès 映射的临界点及周期点

本章从格的包含关系构造同源映射的对偶，并确定两种复合的整数乘法形式。继而研究复环面自同源经 Weierstrass 双覆盖诱导的球面有理映射，推导其临界点、周期点与不变面积测度。

## 163.1 对偶同源与核

设 $E=\mathbb C/\Lambda$、$E'=\mathbb C/\Lambda'$，同源 $\varphi_c:E\to E'$ 对应 $c\ne0$、$c\Lambda\subset\Lambda'$，记次数 $N=[\Lambda':c\Lambda]$。有限商群 $\Lambda'/c\Lambda$ 的阶为 $N$，故由 Lagrange 定理，其中每个元素的 $N$ 倍均为零。因此

$$
N\Lambda'\subset c\Lambda,\qquad
\frac Nc\Lambda'\subset\Lambda.
$$

由上述格包含关系定义从目标环面到源环面的保原点同源：

$$
\widehat\varphi_c:E'\to E,\qquad
[w]_{\Lambda'}\longmapsto[(N/c)w]_\Lambda .
$$

两种复合的复平面提升均为乘 $N$ 的线性映射，故

$$
\widehat\varphi_c\circ\varphi_c=[N]_E,\qquad
\varphi_c\circ\widehat\varphi_c=[N]_{E'} .
$$

由第160章知整数乘法度数为 $N^2$ 且次数相乘，因此 $\deg\widehat\varphi_c=N$。这一反向同源唯一：若另有群同态具有第一条复合等式，由 $\varphi_c$ 满射即知二者相等。本章在复环面群同态意义下称它为对偶同源。

下面确定对偶同源的核。若 $v\in E[N]$，则 $\widehat\varphi_c(\varphi_c(v))=[N]v=0$。反之，若 $w\in\ker\widehat\varphi_c$，取 $v$ 使 $\varphi_c(v)=w$，则 $[N]v=0$。所以

$$
\ker\widehat\varphi_c=\varphi_c(E[N])\cong E[N]/\ker\varphi_c.
$$

上述群同构利用了 $\ker\varphi_c\subset E[N]$（其群阶为 $N$）。由 $|E[N]|=N^2$、$|\ker\varphi_c|=N$，右侧的群阶为 $N$，与对偶同源的次数一致。若 $N=1$，对偶同源即原同源的逆映射；若 $N>1$，则对偶同源不具有逆映射的性质。

例如，自然子群商 $E\to E_K$ 的提升为 $z\mapsto z$，而对偶同源的提升为 $z\mapsto Nz$，因为 $N\Lambda_K\subset\Lambda$。由此可将整数乘法表示为两个次数较低的同源之复合。

## 163.2 自同源诱导的 Lattès 映射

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

也可直接利用商的局部结构证明有理性：在普通点，借助任一局部逆支定义球面函数，其值因偶性而与逆支无关。在分歧点的环面局部参数 $u$ 中，取负为 $u\mapsto-u$；不变的亚纯函数的 Laurent 级数仅含偶次幂，故在商参数 $u^2$ 中仍为亚纯函数。这给出整个 Riemann 球面上的亚纯函数，而球面亚纯函数均为有理函数。

## 163.3 临界点计数与后临界集

对非恒定全纯映射的局部度数，复合满足乘法规律：若两个局部展开的首个非零变化项分别为 $u^m$ 与 $v^n$ 的非零倍，复合首项次数为 $mn$。由同源无分歧、半共轭关系，

$$
e_{R_c}(\pi(z))\,e_\pi(z)=e_\pi(cz).
$$

自同源将 $E[2]$ 映入 $E[2]$。当 $z\in E[2]$ 时，两处的 $\pi$ 局部度数均为二，故 $e_{R_c}(\pi(z))=1$。若 $z\notin E[2]$ 且 $cz\notin E[2]$，局部度数仍为一。故临界点恰对应于以下情形：

$$
z\notin E[2],\qquad cz\in E[2],
$$

此时局部度数二。因此所有临界点都是简单分歧点。因为 $E[2]$ 有四点，每点在 $\varphi_c$ 下恰有 $N$ 个原像，满足 $cz\in E[2]$ 的点共 $4N$ 个；其中恰有四个属于 $E[2]$（全都属于前者）。剩余 $4N-4$ 个点按取负配对，没有固定点，球面临界点数为

$$
\frac{4N-4}{2}=2N-2 .
$$

所得计数与球面次数 $N$ 的 Riemann–Hurwitz 公式相符，并确定了各临界点的局部度数。临界值均属于 $\mathcal B$，且 $R_c(\mathcal B)\subset\mathcal B$，故正向迭代的所有临界值仍属于这个至多四点的集合。因此 Lattès 映射的后临界集有限，对具体乘子 $c$，则未必等于整个 $\mathcal B$。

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

该数为最小周期整除 $k$ 的点数，而非最小周期恰为 $k$ 的点数。记后者为 $p_k$，则 $N^k+1=\sum_{d\mid k}p_d$，从而由 Möbius 反演有 $p_k=\sum_{d\mid k}\mu(k/d)(N^d+1)$，其中 $\mu$ 是数论 Möbius 函数。该式亦可由有限递推关系计算。

这些固定点都为排斥点。若 $z\notin E[2]$，在局部 $\pi'$ 非零，且 $c^kz=\pm z$ 模格，通过求导得到

$$
(R_c^{\circ k})'(\pi(z))
=c^k\frac{\pi'(c^kz)}{\pi'(z)}
=\pm c^k.
$$

符号来自 $\wp'$ 为奇函数。若 $z\in E[2]$，则固定条件意味着 $c^kz=z$ 模格。取基于 $z$ 的环面局部变量 $u$，球面局部坐标中的 $\pi(z+u)$ 的变化首项为 $Au^2$（包括无穷远处用倒数坐标），其中 $A\ne0$。在目标同一个局部坐标下，$\pi(c^kz+c^ku)$ 的变化首项为 $A(c^ku)^2$。故乘子为 $c^{2k}$。两类乘子模长分别为 $|c|^k>1$ 和 $|c|^{2k}>1$，均排斥，且不等于一。

周期点在球面中稠密。事实上，方程 $(c^k-1)z=0$ 的解在复平面的全体提升构成格 $(c^k-1)^{-1}\Lambda$。其基本胞的直径等于源格基本胞直径除以 $|c^k-1|$，随 $k$ 增大趋于零。因此任意 $z\in\mathbb C$ 均可由这些格点逼近；再经环面投影及连续满射 $\pi$，可知球面中每一点都是周期点序列的极限。此结论由格网逼近直接得到。

在固定点处，若用局部坐标 $t$ 将该点移至零，迭代固定点方程的左端为 $R_c^{\circ k}(t)-t=(\alpha-1)t+O(t^2)$，其中 $\alpha$ 为上述乘子。因此每个固定点的交重数均为一，包括以倒数坐标表示的无穷远固定点。

## 163.5 不变概率测度及其密度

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

在每个三次根附近，密度与常数乘 $|x-e|^{-1}$ 同阶，故局部可积；在无穷远附近，密度为 $O(|x|^{-3})$，亦可积。各分歧值的原像为有限点集，故该测度在这些点处无原子。其总质量为一，由归一化面积测度的推前性质保证。该密度不同于通常的旋转不变球面面积密度，而由源椭圆曲线的三次多项式决定。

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
