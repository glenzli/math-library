# 第一百四十九章 有限阶差分方程的 Malmquist、Clunie 与 Mohon'ko 型定理

上一章建立了固定平移的 Nevanlinna 特征比较及差分对数导数估计。本章依次证明有理一阶差分方程的次数必要条件、差分多项式的 Clunie 型邻近估计，以及差分方程的 Mohon'ko 型移动目标亏值定理。后两类结论的估计涉及邻近函数，证明亏值定理时还须区别全半径的绝对误差界与某一增长子序列上的相对误差界。

## 149.1 一阶有理差分方程的次数必要条件

设 $f$ 为超越亚纯有限阶函数、$c\ne0$ 固定，并满足
$$
f(z+c)=R(z,f(z)),
$$
其中 $R(z,w)$ 是 $w$ 的有理函数，系数为 $z$ 的有理函数。$R$ 在 $\mathbb C(z)(w)$ 中约为互素分子和分母，记其关于 $w$ 的次数（即分子、分母次数的最大值）为 $d$。当 $d\ge1$，第144章的变系数有理复合定律给出下式；当 $d=0$，复合函数就是 $z$ 的有理函数，所以下式也直接成立。
$$
T(r,R(z,f(z)))=dT(r,f)+O(\log r).
$$
超越性保证 $f$ 不满足使分母恒零的非平凡有理系数代数方程；复合式按亚纯恒等式理解，孤立可去奇点不影响特征。由原方程及第148章的平移比较，对任意固定 $\eta>0$，
$$
dT(r,f)\le (1+\eta)T(r+|c|,f)+O(\log r).
$$
第133章表明超越亚纯函数有 $T(r,f)/\log r\to+\infty$。若 $d\ge2$，选 $\eta>0$ 足够小，使 $d/(1+\eta)>1$，再取 $1<\kappa<d/(1+\eta)$。由于误差相对于 $T(r,f)$ 趋零，对充分大的 $r$，
$$
T(r+|c|,f)\ge\kappa T(r,f).
$$
从固定足够大的 $r_0$ 起迭代，得到 $T(r_0+k|c|,f)\ge \kappa^k T(r_0,f)$，$k\ge0$。这与有限阶函数的多项式级上界矛盾。因此
$$
\boxed{d\le1.}
$$
若 $d=0$，右端为自变量 $z$ 的有理函数，方程迫使 $f$ 为有理函数，故超越有限阶解必对应 $d=1$。此即差分型 Malmquist 次数必要条件：具有有限阶超越亚纯解的一阶有理差分方程必须是有理系数的 Möbius 迭代（包含线性情形）。这不是解的存在性判据。

有限阶假设不可省略。例如 $f(z)=\exp(e^{(\log2)z})$ 满足 $f(z+1)=f(z)^2$。此函数为超越整函数，且由有理复合的次数公式与平移特征比较可知其不为有限阶；直接在实轴附近估计指数的圆周实部也可证明其特征增长超过任意幂次。

次数反证中的迭代起点 $r_0$ 可取得充分大且 $T(r_0,f)>0$。对任何固定 $\varepsilon>0$，有限阶假设给 $T(r,f)=O(r^{\rho+\varepsilon})$；而当 $|c|>0$，$\kappa^k/(r_0+k|c|)^{\rho+\varepsilon}\to+\infty$，故二者不能同时成立。二重指数例中，沿正实轴有 $f(x)=\exp(2^x)$，因此不是多项式；其对数模显然在此方向超线性增长，但本章判定其 Nevanlinna 阶为无穷所用的是上述次数反证，并不只依赖单一射线的数值增长。

## 149.2 差分多项式的邻近函数与 Clunie 型估计

令 $f\not\equiv0,\infty$ 为超越亚纯有限阶 $\rho$，引入有限多个固定平移 $c_1,\ldots,c_\ell$（可含零）。差分多项式定义为
$$
P(z,f)=\sum_{\gamma} a_\gamma(z)\prod_{j=1}^{\ell} f(z+c_j)^{\gamma_j},
$$
其中各 $\gamma_j$ 为非负整数、系数 $a_\gamma$ 有理、求和有限。总次数为非零系数项中 $|\gamma|=\sum_j\gamma_j$ 的最大值；约定零差分多项式的总次数为零。固定 $\varepsilon>0$，记误差规模
$$
S_\varepsilon(r)=r^{\rho-1+\varepsilon}+\log r,\qquad r\ge2 .
$$
第148章给每个移位比值 $R_j(z)=f(z+c_j)/f(z)$ 的邻近函数为 $O(r^{\rho-1+\varepsilon})$；有理系数的邻近函数为 $O(\log r)$。把每一项写成 $a_\gamma(z) f(z)^{|\gamma|}\prod_j R_j(z)^{\gamma_j}$，取正对数圆平均，利用有限项和、积的邻近估计，得到
$$
m(r,P(z,f))\le d_Pm(r,f)+O(S_\varepsilon(r)),
$$
其中 $d_P$ 为总次数。为保证函数幂只贡献 $d_P m(r,f)$，在逐点估计时先对有限和提出因子 $\max(1,|f(z)|)^{d_P}$，再利用有理系数与平移商的对数正部估计剩余和。这里仅估计 $m$；完整特征还包含极点积分计数，须另行处理。

现在假定亚纯恒等式
$$
f(z)^nP(z,f)=Q(z,f),\qquad n\ge1,\quad d_Q\le n.
$$
若 $P(z,f)\equiv0$，结论 $m(r,P(z,f))=0$ 直接成立。以下考虑 $P(z,f)\not\equiv0$ 的情形，此时 $Q(z,f)\not\equiv0$。在圆周上 $|f(z)|\le1$ 的部分，直接写 $P$ 的各项为上述乘积，由 $|f|^{|\gamma|}\le1$，其正对数积分只贡献 $O(S_\varepsilon)$。在 $|f(z)|>1$ 的部分，使用 $P=Q/f^n$：
$$
P(z,f)=\sum_{\gamma} b_\gamma(z)f(z)^{|\gamma|-n}\prod_j R_j(z)^{\gamma_j}.
$$
因 $|\gamma|\le n$，各显式 $f$ 幂的模至多为一。于是正对数积分也可由有理系数和平移商的邻近函数控制。孤立零极点所成的零测集不影响积分；相关等式按亚纯延拓理解。两部分合并得到差分 Clunie 型估计
$$
\boxed{m(r,P(z,f))=O(S_\varepsilon(r)).}
$$

若还满足 $f^n=Q(z,f)$、$d_Q\le n-1$，将其写成 $f^{n-1}P=Q$、$P=f$（$n\ge2$），得到 $m(r,f)=O(S_\varepsilon(r))$。若 $n=1$，右边零次即为有理函数，已更直接地排除超越解。对于具有有限个极点的 $f$，$N(r,f)=O(\log r)$，故 $T(r,f)=O(S_\varepsilon(r))$。这与超越有限阶矛盾：$\rho>0$ 时选 $0<\varepsilon<\min(\rho/2,1/4)$，由阶的定义存在 $r_k\to\infty$ 使 $T(r_k,f)\ge r_k^{\rho-\varepsilon}$，从而 $S_\varepsilon(r_k)/T(r_k,f)\to0$；$\rho=0$ 时取 $\varepsilon<1$，$S_\varepsilon=O(\log r)$，利用超越的对数增长判据仍矛盾。因此这种次数不等式下的超越有限阶解如存在，必有无穷多个极点。这里不直接限制它的极点重数：平移可以把极点移到另一位置，微分情形的同点阶数比较并不能照搬。

这里增长子序列的选择可明确核验。当 $\rho>0$ 时取 $0<\varepsilon<\min(\rho/2,1/4)$，由上极限的定义可选择 $r_j\to\infty$，使 $T(r_j,f)\ge r_j^{\rho-\varepsilon}$。于是
$$
\frac{S_\varepsilon(r_j)}{T(r_j,f)}
\le r_j^{-1+2\varepsilon}+\frac{\log r_j}{r_j^{\rho-\varepsilon}}\longrightarrow0.
$$
此论证仅需这列充分大的半径，既不要求在其他半径上也有相同下界，也没有使用全半径的相对小量断言。

## 149.3 差分方程的 Mohon'ko 型移动目标定理

设有限阶超越亚纯 $f$ 满足 $P(z,f)=0$，其中 $P$ 为上述差分多项式。给定有理函数 $a(z)$，用同样的每个平移代入该函数，即
$$
P(z,a)=\sum_\gamma a_\gamma(z)\prod_{j=1}^{\ell} a(z+c_j)^{\gamma_j}.
$$
假设 $P(z,a)\not\equiv0$。记 $g=f-a$，它仍为有限阶超越亚纯函数，且 $T(r,g)=T(r,f)+O(\log r)$；移位商 $g(z+c_j)/g(z)$ 服从第148章的邻近界（阶数与 $f$ 相同，由两边加减有理函数的特征比较）。

将每个移位 $f(z+c_j)=a(z+c_j)+g(z+c_j)$ 代入 $P$ 后有限展开：
$$
0=P(z,a)+\sum_{|\beta|\ge1} b_\beta(z)\prod_j g(z+c_j)^{\beta_j},
$$
其中 $b_\beta$ 有理。于圆周上 $0<|g(z)|\le1$ 处，除以非零的 $g(z)P(z,a)$ 得
$$
\frac1{g(z)}=-\sum_{|\beta|\ge1}\frac{b_\beta(z)}{P(z,a)}
g(z)^{|\beta|-1}\prod_j\left(\frac{g(z+c_j)}{g(z)}\right)^{\beta_j}.
$$
各显式的 $g$ 幂的模至多为一，剩余项由有理系数及固定平移商构成；在 $|g|>1$ 的部分，$\log^+(1/|g|)=0$，因此只需估计另一部分的邻近函数。由此得
$$
\boxed{m(r,1/(f-a))=O(S_\varepsilon(r)).}
$$
由第一基本定理及有理目标特征比较，
$$
N(r,1/(f-a))=T(r,f)+O(\log r)-m(r,1/(f-a)).
$$
和第147章一致，移动有理目标的计数以差函数 $f-a$ 的实际零阶为准，二者同时取无穷本身并不计入。移动有理目标的亏值定义为 $\delta(a,f)=1-\limsup_{r\to\infty}N(r,1/(f-a))/T(r,f)$。如果 $\rho=0$，取 $\varepsilon<1$，误差为 $O(\log r)=o(T(r,f))$。如果 $\rho>0$，如上节选充分小的 $\varepsilon$ 与增长子序列 $r_k$，使 $S_\varepsilon(r_k)=o(T(r_k,f))$。在该子序列，计数与特征之比趋一；又全半径上 $N(r,1/(f-a))\le T(r,f)+O(\log r)$，所以其上极限既不小于一也不大于一。得
$$
\boxed{\delta(a,f)=0\quad\text{当 }P(z,a)\not\equiv0.}
$$
所以具有正亏值的有理目标必须满足所给差分多项式方程。逆命题不成立：方程的有理解并非必为原函数的亏值。此处只需证明计数比的上极限为一，不要求对所有有限阶函数证明全半径的相对误差趋零。

进一步，若 $a$ 不满足差分多项式方程，则 $f-a$ 必有无穷多个不同零点。否则因 $f-a$ 是非恒零亚纯函数，其有限个零点的总重数有限，积分计数为 $O(\log r)$，从而由 $T(r,f)/\log r\to\infty$ 得亏值为一，与上式的零亏值矛盾。

## 149.4 指数平移方程的移动目标

取 $f(z)=e^z$、实常数 $c>0$，则 $f(z+c)-e^c f(z)=0$。对于有理目标 $a(z)$，条件 $P(z,a)\equiv0$ 恰是
$$
a(z+c)=e^c a(z).
$$
若 $a$ 非零有理，则当 $z\to\infty$ 有首项 $a(z)\sim A z^m$（$m\in\mathbb Z,A\ne0$），因此 $a(z+c)/a(z)\to1$，矛盾于 $e^c>1$。所以唯一的有理解是 $a\equiv0$。第3节由此说明每个非零有理目标 $a(z)$ 都无亏值，而 $a=0$ 被 $e^z$ 完全遗漏，确有亏值一。这是一个具有有限阶超越解的一阶线性差分方程，也符合第1节的次数限制。

逆命题不成立。例如 $f(z)=\sin z$ 满足 $f(z+2\pi)=f(z)$，目标 $a=0$ 也满足此方程，但其零点为 $\pi k$，$k\in\mathbb Z$，由第132章积分计数得到 $N(r,1/f)=2r/\pi+O(\log r)$。$\sin z=(e^{iz}-e^{-iz})/(2i)$ 是 $e^{iz}$ 的二次有理复合，由第138章以及 $T(r,e^{iz})=r/\pi$ 得 $T(r,\sin z)=2r/\pi+O(1)$。故目标零的亏值为零。Mohon'ko 估计仅保证不满足同一方程的有理目标的亏值为零。

## 习题

<div data-mb-exercise="ch149-ex01">

从变系数有理复合定律和特征平移比较证明有限阶有理一阶差分方程的次数障碍，说明 $d=0$ 的特殊性。

</div>
<div data-mb-exercise="ch149-ex02">

证明一般差分多项式的邻近上界和 Clunie 型估计，严格处理圆周上两类模值区域。

</div>
<div data-mb-exercise="ch149-ex03">

利用 Clunie 型估计证明 $f^n=Q(z,f)$、$d_Q<n$ 的超越有限阶解必须有无穷多个极点。

</div>
<div data-mb-exercise="ch149-ex04">

展开差分多项式在有理目标 $a$ 附近的各项，证明 $P(z,a)\not\equiv0$ 时目标亏值为零，处理有限阶不规则增长。

</div>
<div data-mb-exercise="ch149-ex05">

对 $e^z$ 的线性平移方程与 $\sin z$ 的周期方程核对移动目标的结论，区分必要条件和充分条件。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十九章)
