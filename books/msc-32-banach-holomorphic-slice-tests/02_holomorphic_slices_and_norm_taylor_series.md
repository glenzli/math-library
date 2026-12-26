# 第二章　逐条直线全纯，何时能得到整个球上的 Taylor 展开

逐条直线给出的导数，都是沿固定方向取小步得到的。若每次走小步时方向也一起改变，单独知道每条直线上的误差还不够。另一个问题是，将两条直线的方向相加后，导数和更高阶系数是否遵循对应的代数关系？为此可以先只考察由少数方向张成的平面，再从周围整个球的范数上界读出一个与平面无关的收敛半径。这样的展开才能用于任意小增量，而不是每条直线各写一套公式。

## 把不同切片的系数放在一起

令 $X,Y$ 为复 Banach 空间，$U\subseteq X$ 开。称 $f:U\to Y$ **弱切片全纯**，若对每个仿射复直线 $\zeta\mapsto a+\zeta h$，以及每个 $\lambda\in Y^*$，函数 $\zeta\mapsto\lambda(f(a+\zeta h))$ 在定义该切片的开集上全纯。由定理 1.2，每条切片自身也按 $Y$ 的范数全纯。**局部范数有界**另指每个 $a\in U$ 都有一个包含在 $U$ 内的开球 $B(a,r)$，使 $\sup_{B(a,r)}\|f\|<\infty$。

一个连续的 $n$ 次齐次多项式是形如 $h\mapsto A(h,\ldots,h)$ 的映射，其中 $A:X^n\to Y$ 是连续对称的复 $n$ 线性映射。$n=0$ 时只表示常值。

**定理 2.1（局部有界的切片全纯推出范数 Taylor 展开）。** 若 $f$ 弱切片全纯，且在 $B(a,r)\subset U$ 内有 $\|f\|\le M$，则有连续齐次多项式 $P_n$，满足
$$
f(a+h)=\sum_{n=0}^{\infty}P_n(h),\qquad
\|P_n(h)\|\le M(\|h\|/r)^n\quad(n\ge1,\ \|h\|<r).
$$
$P_0=f(a)$，级数在每个 $\|h\|\le r'<r$ 上一致按范数收敛，且 $f$ 在 $a$ 的复 Fréchet 导数是 $P_1$。特别地，弱切片全纯并且局部范数有界，就推出在 $U$ 上复 Fréchet 可微。

**证明。** 令 $P_n(h)$ 为 $\zeta\mapsto f(a+\zeta h)$ 在 $\zeta=0$ 处的 Taylor 系数，对任意 $h\in X$ 都可定义。保持 $P_0(h)=f(a)$。若 $h\ne0$，在任意 $0<\rho<r/\|h\|$ 上应用第一章的 Cauchy 界，再令 $\rho\uparrow r/\|h\|$，得 $\|P_n(h)\|\le M(\|h\|/r)^n$，其实对所有 $h\ne0$ 都成立。对 $h=0$，正阶系数为零。更换切片参数还给出 $P_n(\alpha h)=\alpha^nP_n(h)$，$n\ge1$。

接下来检验这些沿线系数是否真是多项式。任取有限个方向 $h_1,\ldots,h_m$，在小多圆盘上设
$$
G(z_1,\ldots,z_m)=f(a+z_1h_1+\cdots+z_mh_m).
$$
选 $\rho>0$ 使 $\max_j|z_j|\le2\rho$ 时括号内在 $B(a,r)$，例如要求 $2\rho\sum_j\|h_j\|<r$。$G$ 有范数界 $M$，且各坐标分别全纯。在半径 $\rho$ 的闭多圆盘内，对每个坐标用半径 $\rho$ 的一元 Cauchy 导数界 $M/\rho$。从一个点移到另一个点，每次只改一个坐标，累加各步可得
$$
\|G(z)-G(w)\|\le (M/\rho)\sum_{j=1}^m |z_j-w_j|.
$$
所以 $G$ 在这个闭多圆盘上联合范数连续。现在对每个坐标在半径 $\rho$ 的圆上依次使用 Cauchy 公式。在 $|z_j|\le\theta\rho$、$0<\theta<1$ 上，将每个 Cauchy 核展开成几何级数。这些展开乘起来仍绝对一致收敛，因为 $\sum_{\alpha\in\mathbb N_0^m}\theta^{|\alpha|}=(1-\theta)^{-m}$，因此可逐项积分，得到范数收敛的多元幂级数。对任一坐标向量 $z$，沿 $G(\zeta z)$ 取第 $n$ 阶系数，就是各多重次数 $|\alpha|=n$ 的单项式之和。于是 $P_n$ 在每一个有限维方向空间上是齐次多项式；这个结论先在小坐标邻域成立，再由已证齐次性扩展到整个有限跨度。这里不需要把无限维空间本身写成一组有限坐标。

对 $n\ge1$，用实符号 $\epsilon_j=\pm1$ 在复空间中定义
$$
A_n(h_1,\ldots,h_n)
=\frac{1}{2^n n!}\sum_{\epsilon_1,\ldots,\epsilon_n=\pm1}
   \left(\prod_{j=1}^n\epsilon_j\right)
   P_n\left(\sum_{j=1}^n\epsilon_j h_j\right).
$$
在有限维方向空间内，每个 $n$ 次单项式是 $n$ 个坐标线性泛函之积。将各输入位置平均，得到一个对称多线性式，在对角线处还原该单项式。把这种表示代入上式：被展开项中 $\epsilon_j$ 的次数对每个 $j$ 必须为奇数才不在求和中抵消；总次数是 $n$，因此每个方向必须恰出现一次，所得是 $n$ 线性式的对称化。因为验证加法与数乘只用到有限个向量，$A_n$ 在整个 $X$ 上复多线性、对称，并满足 $P_n(h)=A_n(h,\ldots,h)$。对 $\|h_j\|\le1$，Cauchy 界给出 $\|A_n(h_1,\ldots,h_n)\|\le M n^n/(n!r^n)$，从而 $A_n$ 连续。

最后，若 $\|h\|<r$，沿 $h$ 的切片在 $\zeta=1$ 可以求和，便给出所列展开。余项按几何级数估计，在小闭球上一致收敛，且
$$
\|f(a+h)-f(a)-P_1(h)\|\le
M\frac{(\|h\|/r)^2}{1-\|h\|/r}.
$$
$P_1$ 有界复线性，故它正是复 Fréchet 导数。$\square$

## 只有直线读数为什么不够

一个不连续的代数线性泛函就能定出边界。在 $X=\ell^2(\mathbb C)$ 中，单位向量 $e_j$ 线性无关。将它们延伸到 Hamel 基，在这些单位向量上指定 $L(e_j)=j$，其余基向量取值零，再代数线性延拓。这样 $L$ 在每点都是一个定义良好的复数，而且每条仿射直线上 $L(a+\zeta h)=L(a)+\zeta L(h)$ 是整个平面上的仿射全纯函数。但是 $e_j/j\to0$ 而 $L(e_j/j)=1$，所以 $L$ 甚至不连续。对任意 $\delta>0$，半径 $\delta$ 的球内的向量 $(\delta/2)e_j$ 给出无界读数，正是定理缺少的局部有界性。这个例子只用代数基存在性，不假设它可以由坐标运算连续求值。

## 习题

<div data-mb-exercise="banach-slice-coordinate-exponential">

**2.1** 设 $X=Y=\ell^\infty(\mathbb C)$，$f(x)=(e^{x_j})_j$。写出 $a$ 处的各阶齐次多项式及一阶导数，证明其范数展开在每个有界扰动球上一致收敛。

</div>

<div data-mb-exercise="banach-slice-square-l2-l1">

**2.2** 令 $f:\ell^2(\mathbb C)\to\ell^1(\mathbb C)$，$f(x)=(x_j^2)_j$。写出二阶齐次多项式对应的连续对称双线性映射，给出 Fréchet 导数和范数余项，并解释为什么复共轭不能掺进这个双线性化。

</div>

<div data-mb-exercise="banach-slice-cubic-polarization">

**2.3** 在 $c_0$ 上，设 $P(h)=h_1^2 h_2$，其中 $h_1,h_2$ 是一个向量的前两个坐标。求唯一对称复三线性映射 $A$ 使 $A(h,h,h)=P(h)$，并计算 $A(e_1,e_1,e_2)$。

</div>

<div data-mb-exercise="banach-slice-directional-and-norm-gap">

**2.4** 在本章的代数泛函 $L$ 上考虑 $F(x)=L(x)^2$。证明 $F$ 对每条复仿射直线都全纯，在原点每个固定方向的一阶导数都是零，却仍不在原点连续。说明只检查一阶方向导数为什么找不到问题。

</div>

<div data-mb-exercise="banach-slice-c0-entire-series">

**2.5** 对 $x\in c_0(\mathbb C)$，令 $F(x)=\sum_{j\ge1}x_j^j$。证明这在整个 $c_0$ 上有定义并全纯，求 $DF(a)h$。提示：有限个较大的坐标不影响局部尾部估计。

</div>
